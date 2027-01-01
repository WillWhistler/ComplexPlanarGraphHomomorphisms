module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawPortSizeProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Costed local port-row injectivity

A first-occurrence scan checks that each physical port flag in a raw vertex
row occurs at exactly its present position. This is equivalent to the row
having no duplicate flag. The check is performed for every vertex row by a
second framed-list map. Attachment and completeness are separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeRawPortInjectiveProgram.N := natBitEncoding
open MixedNumericPhysicalCodeRawPortInjectiveProgram
abbrev MixedNumericPhysicalCodeRawPortInjectiveProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodeRawPortInjectiveProgram.Row := listBitEncoding natBitEncoding
abbrev MixedNumericPhysicalCodeRawPortInjectiveProgram.Indexed := prodBitEncoding N N

/-- The first occurrence of one indexed row value equals that index. -/
noncomputable def numericRawPortFirstOccurrenceProgram :
    Program (List ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding Row Indexed) B := by
  let input := prodBitEncoding Row Indexed
  let row : Program _ _ input Row := projectFirst Row Indexed
  let entry : Program _ _ input Indexed := projectSecond Row Indexed
  let index : Program _ _ input N := (projectFirst N N).comp entry
  let flag : Program _ _ input N := (projectSecond N N).comp entry
  let first := (firstIndexFramedList N).comp (flag.fanout row)
  exact equal.comp (first.fanout index)

/-- The first occurrence check tests that a flag first occurs at its index. -/
@[simp] theorem numericRawPortFirstOccurrenceProgram_run
    (row : List ℕ) (index flag : ℕ) :
    numericRawPortFirstOccurrenceProgram.run
      (row, (index, flag)) =
      decide (row.idxOf flag = index) := by
  simp [numericRawPortFirstOccurrenceProgram]

/-- A row is duplicate-free exactly when each of its positions is the
first occurrence of its own flag. -/
theorem numericRawPortRow_nodup_iff_firstOccurrence
    (row : List ℕ) :
    row.Nodup ↔ ∀ index : Fin row.length,
      row.idxOf row[index] = index.val := by
  constructor
  · intro hrow index
    simpa using List.get_idxOf hrow index
  · intro hrow
    apply List.nodup_iff_injective_get.mpr
    intro first second heq
    apply Fin.ext
    calc
      first.val = row.idxOf row[first] := (hrow first).symm
      _ = row.idxOf row[second] :=
        congrArg (fun value => row.idxOf value) heq
      _ = second.val := hrow second

/-- Finite TM2 for duplicate-free flags in one framed vertex port row. -/
noncomputable def numericRawPortRowInjectiveProgram :
    Program (List ℕ) Bool Row B :=
  allTrueFramedListProgram.comp
    ((retainedWordRow numericRawPortFirstOccurrenceProgram).comp
      ((Program.identity Row).fanout (enumerateFramedList N)))

/-- The row injectivity check decides whether a row has distinct entries. -/
@[simp] theorem numericRawPortRowInjectiveProgram_run
    (row : List ℕ) :
    numericRawPortRowInjectiveProgram.run row =
      decide row.Nodup := by
  change allTrueFramedListProgram.run
    ((retainedWordRow numericRawPortFirstOccurrenceProgram).run
      (row, (enumerateFramedList N).run row)) = _
  rw [retainedWordRow_run, enumerateFramedList_run,
    allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  have hentry (entry : ℕ × ℕ) :
      (numericRawPortFirstOccurrenceProgram.run
        (row, entry) = true) ↔
        row.idxOf entry.2 = entry.1 := by
    rcases entry with ⟨index, flag⟩
    simp
  simp only [Function.comp_def]
  simp only [hentry, List.mapIdx_eq_ofFn,
    List.forall_iff_forall_mem,
    List.forall_mem_ofFn_iff]
  simpa using Bool.decide_congr
    (numericRawPortRow_nodup_iff_firstOccurrence row).symm

/-- Raw vertex-port row injectivity, before attachment compatibility and
global flag coverage are checked. -/
abbrev RawNumericPhysicalPortRowsInjective
    (raw : RawShapeCode) : Prop :=
  ∀ row ∈ raw.portFlag, row.Nodup

/-- Check every physically present vertex port row using the standard
framed-list map and first-occurrence TM2. -/
noncomputable def rawNumericPhysicalPortRowsInjectiveProgram :
    Program RawShapeCode Bool
      RawShapeCode.bitEncoding B :=
  allTrueFramedListProgram.comp
    ((mapFramedList numericRawPortRowInjectiveProgram).comp
      rawNumericPhysicalPortTableProgram)

/-- The port rows injectivity check decides whether all port rows are injective. -/
@[simp] theorem rawNumericPhysicalPortRowsInjectiveProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalPortRowsInjectiveProgram.run raw =
      decide (RawNumericPhysicalPortRowsInjective raw) := by
  change allTrueFramedListProgram.run
    ((rawNumericPhysicalPortTableProgram.run raw).map
      numericRawPortRowInjectiveProgram.run) = _
  rw [rawNumericPhysicalPortTableProgram_run,
    allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  simp [Function.comp_def]

/-- Well-formed typed port tables become duplicate-free raw rows. -/
theorem rawNumericPhysicalPortRowsInjective_of_shapeWellFormed
    (shape : ShapeCode) (hwell : shape.WellFormed) :
    RawNumericPhysicalPortRowsInjective
      (RawShapeCode.ofShapeCode shape) := by
  simp only [RawNumericPhysicalPortRowsInjective,
    RawShapeCode.ofShapeCode, List.forall_mem_ofFn_iff]
  intro vertex
  rw [List.map_ofFn]
  apply List.nodup_ofFn.mpr
  intro first second heq
  apply hwell.portFlag_injective vertex
  exact Fin.ext heq

/-- Standard official-code TM2 for local port-row injectivity. -/
noncomputable def mixedNumericPhysicalCodeRawPortInjectiveProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalPortRowsInjective
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalPortRowsInjectiveProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalPortRowsInjective
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPortRowsInjectiveProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalPortRowsInjectiveProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalPortRowsInjective
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalPortRowsInjectiveProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code port injectivity check decides whether the port rows of the code are injective. -/
@[simp] theorem mixedNumericPhysicalCodeRawPortInjectiveProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeRawPortInjectiveProgram.run code =
      decide (RawNumericPhysicalPortRowsInjective
        (RawShapeCode.ofShapeCode code.shape)) := rfl

end SymPlGH.Bridge
