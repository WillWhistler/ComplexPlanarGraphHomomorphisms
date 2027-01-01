module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawPortInjectiveProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Costed raw attachment coverage

For each physically listed flag attachment, the finite machine tests that
its indicated vertex row contains the flag, or that its indicated boundary
slot equals the flag. The attachment row must have the declared flag count.
This is the completeness direction of raw incidence; local port-to-attachment
agreement, boundary agreement, and all flag uniqueness remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.N := natBitEncoding
open MixedNumericPhysicalCodeRawAttachmentCoverageProgram
abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.Row := listBitEncoding natBitEncoding
abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.Rows := listBitEncoding Row
abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.Tables := prodBitEncoding Rows Row
abbrev MixedNumericPhysicalCodeRawAttachmentCoverageProgram.Indexed := prodBitEncoding N N
abbrev CoverageInput := prodBitEncoding Tables Indexed

/-- The raw attachment at one flag refers to an actual matching vertex
port or boundary slot. -/
abbrev NumericRawAttachmentCovered
    (portRows : List (List ℕ))
    (boundaryFlags : List ℕ)
    (flag attachment : ℕ) : Prop :=
  if attachment % 2 = 1 then
    attachment / 2 < boundaryFlags.length ∧
      boundaryFlags[attachment / 2]?.getD 0 = flag
  else
    flag ∈ portRows[attachment / 2]?.getD []

/-- The raw attachment table has one covered entry per declared flag. -/
abbrev RawNumericPhysicalAttachmentCoverage
    (raw : RawShapeCode) : Prop :=
  raw.attach.length = raw.flag_count ∧
    ∀ entry ∈ raw.attach.mapIdx
      (fun flag attachment => (flag, attachment)),
      NumericRawAttachmentCovered raw.portFlag raw.boundaryFlag
        entry.1 entry.2

/-- One finite TM2 resolves an attachment's parity, half-index, and
claimed row/slot, then checks the current flag against that resource. -/
noncomputable def numericRawAttachmentCoverageEntryProgram :
    Program ((List (List ℕ) × List ℕ) × (ℕ × ℕ)) Bool
      CoverageInput B := by
  let tables : Program _ _ CoverageInput Tables :=
    projectFirst Tables Indexed
  let entry : Program _ _ CoverageInput Indexed :=
    projectSecond Tables Indexed
  let ports : Program _ _ CoverageInput Rows :=
    (projectFirst Rows Row).comp tables
  let boundary : Program _ _ CoverageInput Row :=
    (projectSecond Rows Row).comp tables
  let flag : Program _ _ CoverageInput N :=
    (projectFirst N N).comp entry
  let attachment : Program _ _ CoverageInput N :=
    (projectSecond N N).comp entry
  let slot := divTwo.comp attachment
  let odd := parity.comp attachment
  let portRow : Program _ _ CoverageInput Row :=
    (selectFramedListGetD Row []).comp (slot.fanout ports)
  let portFirst := (firstIndexFramedList N).comp
    (flag.fanout portRow)
  let portLength := (lengthFramedList N).comp portRow
  let portCovered := lessThan.comp (portFirst.fanout portLength)
  let boundaryLength := (lengthFramedList N).comp boundary
  let boundaryInRange := lessThan.comp
    (slot.fanout boundaryLength)
  let boundaryFlag := (selectFramedListGetD N 0).comp
    (slot.fanout boundary)
  let boundaryMatches := equal.comp
    (boundaryFlag.fanout flag)
  let boundaryCovered := numericRawBoolAndProgram.comp
    (boundaryInRange.fanout boundaryMatches)
  exact (selectByBool B).comp
    (odd.fanout (boundaryCovered.fanout portCovered))

/-- The coverage entry check tests one attachment entry. -/
@[simp] theorem numericRawAttachmentCoverageEntryProgram_run
    (portRows : List (List ℕ)) (boundaryFlags : List ℕ)
    (flag attachment : ℕ) :
    numericRawAttachmentCoverageEntryProgram.run
      ((portRows, boundaryFlags), (flag, attachment)) =
      decide (NumericRawAttachmentCovered
        portRows boundaryFlags flag attachment) := by
  simp [numericRawAttachmentCoverageEntryProgram,
    NumericRawAttachmentCovered,
    List.idxOf_lt_length_iff]

/-- Literal raw attachment row reader from fixed field four. -/
noncomputable def rawNumericPhysicalAttachmentRowProgram :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding Row :=
  RawShapeCode.fixedNaturalRowProgram 4

/-- The attachment row program computes the attachment row of a raw shape code. -/
@[simp] theorem rawNumericPhysicalAttachmentRowProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalAttachmentRowProgram.run raw = raw.attach :=
  RawShapeCode.fixedNaturalRowProgram_four raw

/-- Literal raw boundary-flag row reader from fixed field seven. -/
noncomputable def rawNumericPhysicalBoundaryFlagRowProgram :
    Program RawShapeCode (List ℕ)
      RawShapeCode.bitEncoding Row :=
  RawShapeCode.fixedNaturalRowProgram 7

/-- The boundary flag row program computes the boundary flag row of a raw shape code. -/
@[simp] theorem rawNumericPhysicalBoundaryFlagRowProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalBoundaryFlagRowProgram.run raw =
      raw.boundaryFlag :=
  RawShapeCode.fixedNaturalRowProgram_seven raw

/-- Scan every physically listed flag attachment against the retained
vertex-port and boundary-flag rows. -/
noncomputable def rawNumericPhysicalAttachmentEntriesProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let table := rawNumericPhysicalPortTableProgram.fanout
    rawNumericPhysicalBoundaryFlagRowProgram
  let indexed := (enumerateFramedList N).comp
    rawNumericPhysicalAttachmentRowProgram
  let scanned := (retainedWordRow
    numericRawAttachmentCoverageEntryProgram).comp
      (table.fanout indexed)
  exact allTrueFramedListProgram.comp scanned

/-- The attachment entries check tests all attachment entries. -/
@[simp] theorem rawNumericPhysicalAttachmentEntriesProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalAttachmentEntriesProgram.run raw =
      decide (∀ entry ∈ raw.attach.mapIdx
        (fun flag attachment => (flag, attachment)),
        NumericRawAttachmentCovered raw.portFlag raw.boundaryFlag
          entry.1 entry.2) := by
  change allTrueFramedListProgram.run
    ((retainedWordRow numericRawAttachmentCoverageEntryProgram).run
      ((rawNumericPhysicalPortTableProgram.run raw,
        rawNumericPhysicalBoundaryFlagRowProgram.run raw),
        (enumerateFramedList N).run
          (rawNumericPhysicalAttachmentRowProgram.run raw))) = _
  rw [retainedWordRow_run, enumerateFramedList_run,
    rawNumericPhysicalPortTableProgram_run,
    rawNumericPhysicalBoundaryFlagRowProgram_run,
    rawNumericPhysicalAttachmentRowProgram_run,
    allTrueFramedListProgram_run]
  simp only [← List.forall_iff_forall_mem, List.forall_map_iff]
  have hentry (entry : ℕ × ℕ) :
      (numericRawAttachmentCoverageEntryProgram.run
        ((raw.portFlag, raw.boundaryFlag), entry) = true) ↔
      NumericRawAttachmentCovered raw.portFlag raw.boundaryFlag
        entry.1 entry.2 := by
    rcases entry with ⟨flag, attachment⟩
    simp
  simp [Function.comp_def, hentry]

/-- The physically listed attachment row has the declared flag count. -/
noncomputable def rawNumericPhysicalAttachmentLengthProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let attachLength := (lengthFramedList N).comp
    rawNumericPhysicalAttachmentRowProgram
  let flag_count := RawShapeCode.scalarNaturalProgram 0
  exact equal.comp (attachLength.fanout flag_count)

/-- The attachment length check tests that there is one attachment per flag. -/
@[simp] theorem rawNumericPhysicalAttachmentLengthProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalAttachmentLengthProgram.run raw =
      decide (raw.attach.length = raw.flag_count) := by
  change decide ((rawNumericPhysicalAttachmentRowProgram.run raw).length =
    (RawShapeCode.scalarNaturalProgram 0).run raw) = _
  rw [rawNumericPhysicalAttachmentRowProgram_run,
    RawShapeCode.scalarNaturalProgram_zero]

/-- Finite polynomial-time attachment-coverage TM2 over the raw shape
encoding. -/
noncomputable def rawNumericPhysicalAttachmentCoverageProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B :=
  numericRawBoolAndProgram.comp
    (rawNumericPhysicalAttachmentLengthProgram.fanout
      rawNumericPhysicalAttachmentEntriesProgram)

/-- The attachment coverage check decides attachment coverage. -/
@[simp] theorem rawNumericPhysicalAttachmentCoverageProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalAttachmentCoverageProgram.run raw =
      decide (RawNumericPhysicalAttachmentCoverage raw) := by
  simp [rawNumericPhysicalAttachmentCoverageProgram,
    RawNumericPhysicalAttachmentCoverage]

/-- Every flag of a well-formed typed shape occurs at the exact vertex
port or boundary slot named by its attachment. -/
theorem rawNumericPhysicalAttachmentCoverage_of_shapeWellFormed
    (shape : ShapeCode) (hwell : shape.WellFormed) :
    RawNumericPhysicalAttachmentCoverage
      (RawShapeCode.ofShapeCode shape) := by
  constructor
  · exact RawShapeCode.ofShapeCode_attach_length shape
  · intro entry hentry
    rcases List.mem_mapIdx.mp hentry with
      ⟨index, hindex, rfl⟩
    have hflag : index < shape.flag_count := by
      simpa [RawShapeCode.ofShapeCode] using hindex
    let flag : Fin shape.flag_count := ⟨index, hflag⟩
    have hattach :
        (RawShapeCode.ofShapeCode shape).attach[index] =
          RawShapeCode.attachmentCode (shape.attach flag) := by
      simp [RawShapeCode.ofShapeCode, flag]
    rw [hattach]
    cases h : shape.attach flag with
    | inl vertex =>
        have hport := hwell.portFlag_complete vertex flag h
        rcases hport with ⟨port, hport⟩
        have hmem : index ∈
            (List.ofFn (shape.portFlag vertex)).map Fin.val := by
          rw [List.map_ofFn]
          apply List.mem_ofFn.mpr
          exact ⟨port, by simp [hport, flag]⟩
        simpa [NumericRawAttachmentCovered,
          RawShapeCode.attachmentCode,
          RawShapeCode.ofShapeCode] using hmem
    | inr boundary =>
        have hboundary := hwell.boundaryFlag_complete
          boundary flag h
        have hslot :
            (RawShapeCode.ofShapeCode shape).boundaryFlag[boundary.val]?.getD 0 =
              (shape.boundaryFlag boundary).val := by
          simp [RawShapeCode.ofShapeCode]
        have hval : (shape.boundaryFlag boundary).val = index := by
          simpa [flag] using (congrArg Fin.val hboundary).symm
        have hdiv : (2 * boundary.val + 1) / 2 = boundary.val := by
          omega
        have hodd : (2 * boundary.val + 1) % 2 = 1 := by
          omega
        simp [NumericRawAttachmentCovered,
          RawShapeCode.attachmentCode,
          hodd, hdiv, RawShapeCode.ofShapeCode, hval]

/-- The attachment-coverage check on the official raw-backed numeric
labelled-code encoding. Label words are retained unchanged. -/
noncomputable def mixedNumericPhysicalCodeRawAttachmentCoverageProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalAttachmentCoverage
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalAttachmentCoverageProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalAttachmentCoverage
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalAttachmentCoverageProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalAttachmentCoverageProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalAttachmentCoverage
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalAttachmentCoverageProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code attachment coverage check decides attachment coverage of the code. -/
@[simp] theorem mixedNumericPhysicalCodeRawAttachmentCoverageProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeRawAttachmentCoverageProgram.run code =
      decide (RawNumericPhysicalAttachmentCoverage
        (RawShapeCode.ofShapeCode code.shape)) := rfl

end SymPlGH.Bridge
