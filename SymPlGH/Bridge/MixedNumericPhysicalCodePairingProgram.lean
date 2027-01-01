module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeLabelBoundProgram
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Finite

/-!
# Finite TM2 for the pairing clauses of a raw physical shape

The machine reads the flag count and pairing row of a raw shape. It checks
that the row has exactly one entry per flag and, at every physical row
position, that the partner is in range, different from that position, and
points back to it. This is only the pairing part of shape well-formedness;
attachment and port-table checks remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodePairingProgram.NumericCode := LabelledCode (fun _ => ℕ)
open MixedNumericPhysicalCodePairingProgram
abbrev MixedNumericPhysicalCodePairingProgram.N := natBitEncoding
abbrev MixedNumericPhysicalCodePairingProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodePairingProgram.Row := listBitEncoding natBitEncoding
abbrev MixedNumericPhysicalCodePairingProgram.Indexed := prodBitEncoding natBitEncoding natBitEncoding

/-- One physical pairing-row position has an in-range, distinct partner
whose own row entry points back to that position. -/
abbrev NumericPhysicalPairingEntryValid
    (row : List ℕ) (index partner : ℕ) : Prop :=
  partner < row.length ∧ partner ≠ index ∧
    row[partner]?.getD 0 = index

/-- Exact raw pairing condition recognized by the finite TM2. -/
abbrev RawNumericPhysicalPairingValid (raw : RawShapeCode) : Prop :=
  raw.pairing.length = raw.flag_count ∧
    ∀ entry ∈ raw.pairing.mapIdx
      (fun index partner => (index, partner)),
      NumericPhysicalPairingEntryValid raw.pairing entry.1 entry.2

/-- One finite client checks an indexed pairing entry against a retained
copy of the full pairing row. -/
noncomputable def numericPhysicalPairingEntryProgram :
    Program (List ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding Row Indexed) B := by
  let input := prodBitEncoding Row Indexed
  let row : Program _ _ input Row := projectFirst Row Indexed
  let entry : Program _ _ input Indexed := projectSecond Row Indexed
  let index : Program _ _ input N :=
    (projectFirst N N).comp entry
  let partner : Program _ _ input N :=
    (projectSecond N N).comp entry
  let rowLength : Program _ _ input N :=
    (lengthFramedList N).comp row
  let inRange : Program _ _ input B :=
    lessThan.comp (partner.fanout rowLength)
  let same : Program _ _ input B :=
    equal.comp (partner.fanout index)
  let notBool : Program Bool Bool B B :=
    ofFiniteDomain B B Bool.not
  let distinct : Program _ _ input B := notBool.comp same
  let atPartner : Program _ _ input N :=
    (selectFramedListGetD N 0).comp
      (partner.fanout row)
  let back : Program _ _ input B :=
    equal.comp (atPartner.fanout index)
  let andBool : Program (Bool × Bool) Bool
      (prodBitEncoding B B) B :=
    ofFiniteDomain _ _ (fun flags => flags.1 && flags.2)
  exact andBool.comp
    (inRange.fanout (andBool.comp (distinct.fanout back)))

/-- The pairing entry check tests one pairing entry. -/
@[simp] theorem numericPhysicalPairingEntryProgram_run
    (row : List ℕ) (index partner : ℕ) :
    numericPhysicalPairingEntryProgram.run (row, (index, partner)) =
      decide (NumericPhysicalPairingEntryValid row index partner) := by
  simp [numericPhysicalPairingEntryProgram,
    NumericPhysicalPairingEntryValid]

/-- Literal reader of raw pairing field five. -/
noncomputable def rawNumericPhysicalPairingRowProgram :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding Row :=
  RawShapeCode.fixedNaturalRowProgram 5

/-- The pairing row program returns the pairing. -/
@[simp] theorem rawNumericPhysicalPairingRowProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPairingRowProgram.run raw = raw.pairing :=
  RawShapeCode.fixedNaturalRowProgram_five raw

/-- Scan the pairing row with self-lookup at every physically enumerated
position. The retained-row machine preserves the complete row in each
client call. -/
noncomputable def rawNumericPhysicalPairingEntriesProgram :
    Program RawShapeCode Bool
      RawShapeCode.bitEncoding B := by
  let row := rawNumericPhysicalPairingRowProgram
  let indexed := (enumerateFramedList N).comp row
  let paired := row.fanout indexed
  let checked := (retainedWordRow
    numericPhysicalPairingEntryProgram).comp paired
  exact allTrueFramedListProgram.comp checked

/-- The pairing entries check tests all pairing entries. -/
@[simp] theorem rawNumericPhysicalPairingEntriesProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPairingEntriesProgram.run raw =
      decide (∀ entry ∈ raw.pairing.mapIdx
        (fun index partner => (index, partner)),
        NumericPhysicalPairingEntryValid
          raw.pairing entry.1 entry.2) := by
  change allTrueFramedListProgram.run
    ((retainedWordRow numericPhysicalPairingEntryProgram).run
      (rawNumericPhysicalPairingRowProgram.run raw,
        (enumerateFramedList N).run
          (rawNumericPhysicalPairingRowProgram.run raw))) = _
  rw [retainedWordRow_run, enumerateFramedList_run,
    rawNumericPhysicalPairingRowProgram_run]
  rw [allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  have hentry (entry : ℕ × ℕ) :
      (numericPhysicalPairingEntryProgram.run
        (raw.pairing, entry) = true) ↔
      NumericPhysicalPairingEntryValid
        raw.pairing entry.1 entry.2 := by
    rcases entry with ⟨index, partner⟩
    simp
  simp [Function.comp_def, hentry]

/-- Check that the raw pairing row has exactly the declared number of
flags, separately from the per-entry involution check. -/
noncomputable def rawNumericPhysicalPairingLengthProgram :
    Program RawShapeCode Bool
      RawShapeCode.bitEncoding B := by
  let rowLength := (lengthFramedList N).comp
    rawNumericPhysicalPairingRowProgram
  let flag_count := RawShapeCode.scalarNaturalProgram 0
  exact equal.comp (rowLength.fanout flag_count)

/-- The pairing length check tests that the pairing has one entry per flag. -/
@[simp] theorem rawNumericPhysicalPairingLengthProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPairingLengthProgram.run raw =
      decide (raw.pairing.length = raw.flag_count) := by
  change decide ((rawNumericPhysicalPairingRowProgram.run raw).length =
    (RawShapeCode.scalarNaturalProgram 0).run raw) = _
  rw [rawNumericPhysicalPairingRowProgram_run,
    RawShapeCode.scalarNaturalProgram_zero]

/-- Finite polynomial-time TM2 for pairing row length, range,
fixed-point freedom, and involution on a raw shape. -/
noncomputable def rawNumericPhysicalPairingProgram :
    Program RawShapeCode Bool
      RawShapeCode.bitEncoding B := by
  let andBool : Program (Bool × Bool) Bool
      (prodBitEncoding B B) B :=
    ofFiniteDomain _ _ (fun flags => flags.1 && flags.2)
  exact andBool.comp
    (rawNumericPhysicalPairingLengthProgram.fanout
      rawNumericPhysicalPairingEntriesProgram)

/-- The pairing check decides validity of the pairing. -/
@[simp] theorem rawNumericPhysicalPairingProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPairingProgram.run raw =
      decide (RawNumericPhysicalPairingValid raw) := by
  simp [rawNumericPhysicalPairingProgram,
    RawNumericPhysicalPairingValid]

/-- The exact pairing checker on the official raw-backed numeric labelled
code encoding. The label words are carried unchanged and ignored. -/
noncomputable def mixedNumericPhysicalCodePairingProgram :
    Program NumericCode Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalPairingValid
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalPairingProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : NumericCode =>
        decide (RawNumericPhysicalPairingValid
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPairingProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalPairingProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : NumericCode =>
        decide (RawNumericPhysicalPairingValid
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPairingProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code pairing check decides validity of the pairing of the code. -/
@[simp] theorem mixedNumericPhysicalCodePairingProgram_run
    (code : NumericCode) :
    mixedNumericPhysicalCodePairingProgram.run code =
      decide (RawNumericPhysicalPairingValid
        (RawShapeCode.ofShapeCode code.shape)) := rfl

/-- A typed well-formed shape satisfies the raw pairing length, range,
fixed-point-free, and involution checks after exact raw serialization. -/
theorem rawNumericPhysicalPairingValid_of_shapeWellFormed
    (shape : ShapeCode) (hwell : shape.WellFormed) :
    RawNumericPhysicalPairingValid
      (RawShapeCode.ofShapeCode shape) := by
  constructor
  · simp [RawShapeCode.ofShapeCode]
  · simp only [RawShapeCode.ofShapeCode,
      List.map_ofFn, List.mapIdx_eq_ofFn,
      List.length_ofFn,
      List.forall_mem_ofFn_iff]
    intro flag
    have hpartner := (shape.pairing flag).isLt
    refine ⟨?_, ?_, ?_⟩
    · simp
    · intro heq
      apply hwell.pairing_fixedPointFree flag
      apply Fin.ext
      simpa [List.get_ofFn] using heq
    · have hpartner' : (shape.pairing flag).val <
          (List.ofFn (Fin.val ∘ shape.pairing)).length := by simp
      simpa [hpartner', List.getElem_ofFn] using
        congrArg Fin.val (hwell.pairing_involutive flag)

end SymPlGH.Bridge
