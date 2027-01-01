module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawAttachmentCoverageProgram

/-!
# Costed reverse port-to-attachment agreement for closed shapes

Every physically listed vertex port flag must be an in-range attachment
entry, and that entry must be even and name the listing vertex. The row
scanner carries the complete attachment table, then carries the vertex
index across its own port row. Boundary clauses are deliberately excluded;
the final W4 use assumes the checked closed header.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeRawClosedPortOwnerProgram.N := natBitEncoding
open MixedNumericPhysicalCodeRawClosedPortOwnerProgram
abbrev MixedNumericPhysicalCodeRawClosedPortOwnerProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodeRawClosedPortOwnerProgram.Row := listBitEncoding natBitEncoding
private abbrev Rows := listBitEncoding Row
abbrev MixedNumericPhysicalCodeRawClosedPortOwnerProgram.Indexed := prodBitEncoding N N
abbrev MixedNumericPhysicalCodeRawClosedPortOwnerProgram.Block := prodBitEncoding N Row

/-- A listed vertex port points to an existing even attachment whose
half-index is exactly the listing vertex. -/
abbrev NumericRawClosedPortOwnerMatches
    (attachments : List ℕ) (vertex flag : ℕ) : Prop :=
  flag < attachments.length ∧
    attachments[flag]?.getD 0 % 2 = 0 ∧
    attachments[flag]?.getD 0 / 2 = vertex

/-- Per-port finite TM2 with an explicit attachment-index guard. -/
noncomputable def numericRawClosedPortOwnerEntryProgram :
    Program (List ℕ × (ℕ × ℕ)) Bool
      (prodBitEncoding Row Indexed) B := by
  let input := prodBitEncoding Row Indexed
  let attach : Program _ _ input Row := projectFirst Row Indexed
  let entry : Program _ _ input Indexed := projectSecond Row Indexed
  let vertex : Program _ _ input N := (projectFirst N N).comp entry
  let flag : Program _ _ input N := (projectSecond N N).comp entry
  let attachLength : Program _ _ input N :=
    (lengthFramedList N).comp attach
  let inRange := lessThan.comp (flag.fanout attachLength)
  let atFlag := (selectFramedListGetD N 0).comp
    (flag.fanout attach)
  let even : Program _ _ input B :=
    (ofFiniteDomain B B Bool.not).comp (parity.comp atFlag)
  let owner := divTwo.comp atFlag
  let same := equal.comp (owner.fanout vertex)
  exact numericRawBoolAndProgram.comp
    (inRange.fanout
      (numericRawBoolAndProgram.comp (even.fanout same)))

/-- The port owner entry check tests one flag of a vertex. -/
@[simp] theorem numericRawClosedPortOwnerEntryProgram_run
    (attachments : List ℕ) (vertex flag : ℕ) :
    numericRawClosedPortOwnerEntryProgram.run
      (attachments, (vertex, flag)) =
      decide (NumericRawClosedPortOwnerMatches
        attachments vertex flag) := by
  have hparity :
      (! decide (attachments[flag]?.getD 0 % 2 = 1)) =
        decide (attachments[flag]?.getD 0 % 2 = 0) := by
    by_cases hodd : attachments[flag]?.getD 0 % 2 = 1
    · have hzero : attachments[flag]?.getD 0 % 2 ≠ 0 := by omega
      simp [hodd]
    · have hzero : attachments[flag]?.getD 0 % 2 = 0 := by omega
      simp [hzero]
  simp [numericRawClosedPortOwnerEntryProgram,
    NumericRawClosedPortOwnerMatches, hparity]

/-- The attachment table and one vertex index are retained across that
vertex's complete physical port row. -/
noncomputable def numericRawClosedPortOwnerBlockProgram :
    Program (List ℕ × (ℕ × List ℕ)) Bool
      (prodBitEncoding Row Block) B := by
  let input := prodBitEncoding Row Block
  let attachments : Program _ _ input Row := projectFirst Row Block
  let block : Program _ _ input Block := projectSecond Row Block
  let vertex : Program _ _ input N :=
    (projectFirst N Row).comp block
  let flags : Program _ _ input Row :=
    (projectSecond N Row).comp block
  let client := numericRawClosedPortOwnerEntryProgram.comp
    (associateRightProduct Row N N)
  let checks := (retainedWordRow client).comp
    ((attachments.fanout vertex).fanout flags)
  exact allTrueFramedListProgram.comp checks

/-- The port owner block check tests all flags of a vertex. -/
@[simp] theorem numericRawClosedPortOwnerBlockProgram_run
    (attachments : List ℕ) (vertex : ℕ) (flags : List ℕ) :
    numericRawClosedPortOwnerBlockProgram.run
      (attachments, (vertex, flags)) =
      decide (∀ flag ∈ flags,
        NumericRawClosedPortOwnerMatches
          attachments vertex flag) := by
  change allTrueFramedListProgram.run
    ((retainedWordRow
      (numericRawClosedPortOwnerEntryProgram.comp
        (associateRightProduct Row N N))).run
      ((attachments, vertex), flags)) = _
  rw [retainedWordRow_run, allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  simp [Function.comp_def,
    numericRawClosedPortOwnerEntryProgram_run]

/-- Reverse local owner agreement for all physically present raw vertex
port rows. -/
abbrev RawNumericPhysicalClosedPortOwnersMatch
    (raw : RawShapeCode) : Prop :=
  ∀ block ∈ raw.portFlag.mapIdx
    (fun vertex flags => (vertex, flags)),
    ∀ flag ∈ block.2,
      NumericRawClosedPortOwnerMatches
        raw.attach block.1 flag

/-- Full raw closed-port owner scanner, using two nested polynomial-time
retained-row hosts. -/
noncomputable def rawNumericPhysicalClosedPortOwnerProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let attach := rawNumericPhysicalAttachmentRowProgram
  let ports := rawNumericPhysicalPortTableProgram
  let indexed := (enumerateFramedList Row).comp ports
  let checks := (retainedWordRow
    numericRawClosedPortOwnerBlockProgram).comp
      (attach.fanout indexed)
  exact allTrueFramedListProgram.comp checks

/-- The port owner check decides whether the port owners match. -/
@[simp] theorem rawNumericPhysicalClosedPortOwnerProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalClosedPortOwnerProgram.run raw =
      decide (RawNumericPhysicalClosedPortOwnersMatch raw) := by
  change allTrueFramedListProgram.run
    ((retainedWordRow numericRawClosedPortOwnerBlockProgram).run
      (rawNumericPhysicalAttachmentRowProgram.run raw,
        (enumerateFramedList Row).run
          (rawNumericPhysicalPortTableProgram.run raw))) = _
  rw [retainedWordRow_run, enumerateFramedList_run,
    rawNumericPhysicalAttachmentRowProgram_run,
    rawNumericPhysicalPortTableProgram_run,
    allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  have hblock (block : ℕ × List ℕ) :
      (numericRawClosedPortOwnerBlockProgram.run
        (raw.attach, block) = true) ↔
      ∀ flag ∈ block.2,
        NumericRawClosedPortOwnerMatches
          raw.attach block.1 flag := by
    rcases block with ⟨vertex, flags⟩
    simp
  simp [Function.comp_def, hblock,
    List.forall_iff_forall_mem]

/-- Correct typed vertex-port attachments pass the reverse raw owner
check. This direction does not require the shape to be closed. -/
theorem rawNumericPhysicalClosedPortOwnersMatch_of_shapeWellFormed
    (shape : ShapeCode) (hwell : shape.WellFormed) :
    RawNumericPhysicalClosedPortOwnersMatch
      (RawShapeCode.ofShapeCode shape) := by
  simp only [RawNumericPhysicalClosedPortOwnersMatch,
    RawShapeCode.ofShapeCode, List.mapIdx_eq_ofFn,
    List.length_ofFn, List.forall_mem_ofFn_iff]
  intro vertex flagValue hflagValue
  simp only [List.get_ofFn,
    List.map_ofFn] at hflagValue
  rcases List.mem_ofFn.mp hflagValue with ⟨port, hport⟩
  have hflagEq : flagValue =
      (shape.portFlag vertex port).val := by simpa using hport.symm
  subst flagValue
  let flag := shape.portFlag vertex port
  have howner := hwell.attach_portFlag vertex port
  have hrange : flag.val <
      (RawShapeCode.ofShapeCode shape).attach.length := by
    simp [RawShapeCode.ofShapeCode]
  exact ⟨hrange,
    by simp [howner, RawShapeCode.attachmentCode],
    by simp [howner, RawShapeCode.attachmentCode]⟩

/-- Official raw-backed code program for reverse local port attachment
agreement. -/
noncomputable def mixedNumericPhysicalCodeRawClosedPortOwnerProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalClosedPortOwnersMatch
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalClosedPortOwnerProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalClosedPortOwnersMatch
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalClosedPortOwnerProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalClosedPortOwnerProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalClosedPortOwnersMatch
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalClosedPortOwnerProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code port owner check decides whether the port owners of the code match. -/
@[simp] theorem mixedNumericPhysicalCodeRawClosedPortOwnerProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeRawClosedPortOwnerProgram.run code =
      decide (RawNumericPhysicalClosedPortOwnersMatch
        (RawShapeCode.ofShapeCode code.shape)) := rfl

end SymPlGH.Bridge
