module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawRowCheckProgram
public import SymPlGH.Bridge.MixedNumericPhysicalCodeRawClosedIncidenceConverse

/-!
# Costed closed-shape validation for the flag LP source

The raw closed-incidence and pairing machines check
the typed `ShapeCode` tables. The raw-backed shape encoding is exactly
the raw table word, so their conjunction gives a source-paid closed
well-formedness test on the flag-LP input's first component.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev RawTupleEncoding :=
  prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
abbrev FiniteNetworkFlagRawShapeCheckProgram.RawTailEncoding :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (listBitEncoding RawTupleEncoding)
open FiniteNetworkFlagRawShapeCheckProgram

/-- Reuse the two raw-table validators on a raw shape word. -/
noncomputable def rawClosedShapeCheckProgram :
    Program RawShapeCode Bool RawShapeCode.bitEncoding
      boolBitEncoding :=
  numericRawBoolAndProgram.comp
    (rawNumericPhysicalClosedIncidenceProgram.fanout
      rawNumericPhysicalPairingProgram)

private theorem rawClosedShapeCheckProgram_run
    (raw : RawShapeCode) :
    rawClosedShapeCheckProgram.run raw =
      decide (RawNumericPhysicalClosedIncidenceValid raw ∧
        RawNumericPhysicalPairingValid raw) := by
  simp [rawClosedShapeCheckProgram]

/-- Costed closed-shape checker on the exact raw-backed typed shape
word, without an intermediate label table. -/
noncomputable def finiteNetworkShapeClosedWellFormedProgram :
    Program ShapeCode Bool ShapeCode.rawBackedBitEncoding
      boolBitEncoding where
  run code := rawClosedShapeCheckProgram.run
    (RawShapeCode.ofShapeCode code)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        rawClosedShapeCheckProgram.run
          (RawShapeCode.ofShapeCode code))
      (raw := rawClosedShapeCheckProgram.outputSize)
    · intro code
      rfl
    · intro code
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := fun code : ShapeCode =>
        rawClosedShapeCheckProgram.run
          (RawShapeCode.ofShapeCode code))
      (raw := rawClosedShapeCheckProgram.polytime)
    · intro code
      rfl
    · intro code
      rfl

/-- The raw validation result is precisely typed closed
well-formedness, by the incidence and pairing converse. -/
theorem finiteNetworkShapeClosedWellFormedProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeClosedWellFormedProgram.run code =
      decide (code.WellFormed ∧ code.boundaryCount = 0) := by
  let labelled : LabelledCode (fun _ => ℕ) :=
    { shape := code, signatureCode := fun _ => 0 }
  have h := mixedNumericPhysicalCodeClosedWellFormedProgram_run labelled
  change
    (decide (RawNumericPhysicalClosedIncidenceValid
      (RawShapeCode.ofShapeCode code)) &&
      decide (RawNumericPhysicalPairingValid
        (RawShapeCode.ofShapeCode code))) =
      decide (code.WellFormed ∧ code.boundaryCount = 0) at h
  simpa [finiteNetworkShapeClosedWellFormedProgram,
    rawClosedShapeCheckProgram_run] using h

/-- Project the typed shape from the full flag-LP raw source and
validate its closed numeric incidence in standard-TM2 time. -/
noncomputable def finiteNetworkFlagRawShapeCheckProgram :
    Program FiniteNetworkFlagRawInput Bool
      finiteNetworkFlagRawInputEncoding boolBitEncoding :=
  finiteNetworkShapeClosedWellFormedProgram.comp
    (projectFirst ShapeCode.rawBackedBitEncoding RawTailEncoding)

/-- The shape check accepts exactly the well-formed closed shapes. -/
@[simp] theorem finiteNetworkFlagRawShapeCheckProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawShapeCheckProgram.run input =
      decide (input.1.WellFormed ∧ input.1.boundaryCount = 0) := by
  exact finiteNetworkShapeClosedWellFormedProgram_run input.1

end SymPlGH.Bridge
