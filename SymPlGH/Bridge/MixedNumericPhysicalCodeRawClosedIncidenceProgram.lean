module

public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawClosedPortOwnerProgram

/-!
# Costed closed raw incidence check

The four independently checked raw vertex-incidence scans are combined with
an explicit closed boundary header and empty boundary-flag row. The result
is one polynomial-time TM2 on the official raw-backed numeric labelled-code
encoding. Pairing is checked by a separate TM2, and planar rotation is a
separate property of the decoded network.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeRawClosedIncidenceProgram.N := natBitEncoding
open MixedNumericPhysicalCodeRawClosedIncidenceProgram
abbrev MixedNumericPhysicalCodeRawClosedIncidenceProgram.B := boolBitEncoding
abbrev MixedNumericPhysicalCodeRawClosedIncidenceProgram.Row := listBitEncoding natBitEncoding

/-- Exact raw closed incidence condition certified by the combined TM2. -/
abbrev RawNumericPhysicalClosedIncidenceValid
    (raw : RawShapeCode) : Prop :=
  (raw.boundaryCount = 0 ∧ raw.boundaryFlag.length = 0) ∧
    (RawNumericPhysicalPortRowsSized raw ∧
      RawNumericPhysicalPortRowsInjective raw) ∧
    (RawNumericPhysicalAttachmentCoverage raw ∧
      RawNumericPhysicalClosedPortOwnersMatch raw)

/-- A finite raw-shape TM2 reads boundary header field two and boundary
flag row seven, requiring both counts to be zero. -/
noncomputable def rawNumericPhysicalEmptyBoundaryProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let boundaryCount := RawShapeCode.scalarNaturalProgram 2
  let flagLength := (lengthFramedList N).comp
    rawNumericPhysicalBoundaryFlagRowProgram
  let zero := constant RawShapeCode.bitEncoding N 0
  let countZero := equal.comp (boundaryCount.fanout zero)
  let rowZero := equal.comp (flagLength.fanout zero)
  exact numericRawBoolAndProgram.comp
    (countZero.fanout rowZero)

/-- The empty boundary check tests that there are no boundary flags. -/
@[simp] theorem rawNumericPhysicalEmptyBoundaryProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalEmptyBoundaryProgram.run raw =
      decide (raw.boundaryCount = 0 ∧
        raw.boundaryFlag.length = 0) := by
  change (decide ((RawShapeCode.scalarNaturalProgram 2).run raw = 0) &&
    decide ((rawNumericPhysicalBoundaryFlagRowProgram.run raw).length = 0)) = _
  rw [RawShapeCode.scalarNaturalProgram_two,
    rawNumericPhysicalBoundaryFlagRowProgram_run]
  simp

/-- One raw checker for the four numeric incidence layers and the closed
boundary condition. -/
noncomputable def rawNumericPhysicalClosedIncidenceProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding B := by
  let vertices := numericRawBoolAndProgram.comp
    (rawNumericPhysicalPortRowsSizeProgram.fanout
      rawNumericPhysicalPortRowsInjectiveProgram)
  let attachments := numericRawBoolAndProgram.comp
    (rawNumericPhysicalAttachmentCoverageProgram.fanout
      rawNumericPhysicalClosedPortOwnerProgram)
  exact numericRawBoolAndProgram.comp
    (rawNumericPhysicalEmptyBoundaryProgram.fanout
      (numericRawBoolAndProgram.comp
        (vertices.fanout attachments)))

/-- The closed incidence check decides closed incidence validity. -/
@[simp] theorem rawNumericPhysicalClosedIncidenceProgram_run
    (raw : RawShapeCode) :
    rawNumericPhysicalClosedIncidenceProgram.run raw =
      decide (RawNumericPhysicalClosedIncidenceValid raw) := by
  simp [rawNumericPhysicalClosedIncidenceProgram,
    RawNumericPhysicalClosedIncidenceValid,
    Bool.and_assoc]

/-- The official raw-backed numeric labelled code carries the same closed
incidence validator, with its complete label word retained byte for byte. -/
noncomputable def mixedNumericPhysicalCodeRawClosedIncidenceProgram :
    Program (LabelledCode (fun _ => ℕ)) Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)) B where
  run code := decide (RawNumericPhysicalClosedIncidenceValid
    (RawShapeCode.ofShapeCode code.shape))
  outputSize := by
    let raw := rawNumericPhysicalClosedIncidenceProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolynomialOutputSize.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalClosedIncidenceValid
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.outputSize)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalClosedIncidenceProgram_run
          (RawShapeCode.ofShapeCode code.shape))
  polytime := by
    let raw := rawNumericPhysicalClosedIncidenceProgram.comp
      (projectFirst RawShapeCode.bitEncoding Row)
    apply PolytimeComputable.transport_encoding
      (inputMap := mixedNumericPhysicalCodeRawLabels)
      (function := fun code : LabelledCode (fun _ => ℕ) =>
        decide (RawNumericPhysicalClosedIncidenceValid
          (RawShapeCode.ofShapeCode code.shape)))
      (raw := raw.polytime)
    · exact mixedNumericPhysicalCodeRawLabels_encode
    · intro code
      exact congrArg B.encode
        (rawNumericPhysicalClosedIncidenceProgram_run
          (RawShapeCode.ofShapeCode code.shape))

/-- The code closed incidence check decides closed incidence validity of the code. -/
@[simp] theorem mixedNumericPhysicalCodeRawClosedIncidenceProgram_run
    (code : LabelledCode (fun _ => ℕ)) :
    mixedNumericPhysicalCodeRawClosedIncidenceProgram.run code =
      decide (RawNumericPhysicalClosedIncidenceValid
        (RawShapeCode.ofShapeCode code.shape)) := rfl

/-- Any well-formed closed typed shape passes all four raw incidence
scanners and the explicit boundary-row check. -/
theorem rawNumericPhysicalClosedIncidenceValid_of_shapeWellFormed
    (shape : ShapeCode) (hwell : shape.WellFormed)
    (hclosed : shape.boundaryCount = 0) :
    RawNumericPhysicalClosedIncidenceValid
      (RawShapeCode.ofShapeCode shape) := by
  refine ⟨⟨by simpa using hclosed, ?_⟩,
    ⟨rawNumericPhysicalPortRowsSized_of_tablesWellSized _
      (RawShapeCode.ofShapeCode_tablesWellSized shape),
      rawNumericPhysicalPortRowsInjective_of_shapeWellFormed
        shape hwell⟩,
    ⟨rawNumericPhysicalAttachmentCoverage_of_shapeWellFormed
      shape hwell,
      rawNumericPhysicalClosedPortOwnersMatch_of_shapeWellFormed
        shape hwell⟩⟩
  simp [RawShapeCode.ofShapeCode, hclosed]

end SymPlGH.Bridge
