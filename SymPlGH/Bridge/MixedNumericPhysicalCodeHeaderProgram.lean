module

public import SymPlGH.Diagram.CodeLabelledWordEncoding
public import SymPlGH.Diagram.RawGlueMachineFields
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid closed and circle-free check for numeric mixed codes

The fixed-palette numeric code uses the raw-backed labelled
shape encoding with natural signature indices. This finite TM2 reads
the two scalar shape-header fields and returns true exactly when both
are zero. It is one necessary syntactic check of the typed decoder,
not a complete palette, arity, sort or variance validator.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev MixedNumericPhysicalCodeHeaderProgram.NumericCode := LabelledCode (fun _ => ℕ)
open MixedNumericPhysicalCodeHeaderProgram

abbrev MixedNumericPhysicalCodeHeaderProgram.rawPayloadEncoding :
    BitEncoding (RawShapeCode × List (List Bool)) :=
  prodBitEncoding RawShapeCode.bitEncoding
    (listBitEncoding bitstringEncoding)

def rawPayload (code : NumericCode) :
    RawShapeCode × List (List Bool) :=
  (RawShapeCode.ofShapeCode code.shape,
    LabelledCode.encodedWords (fun _ => natBitEncoding) code)

theorem rawPayload_encode (code : NumericCode) :
    rawPayloadEncoding.encode (rawPayload code) =
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding)).encode code := rfl

/-- Finite TM2 extraction of the exposed-boundary and vertex-free
circle counters from the raw numeric shape record. -/
noncomputable def rawHeaderCountsProgram :
    Program (RawShapeCode × List (List Bool)) (ℕ × ℕ)
      rawPayloadEncoding
      (prodBitEncoding natBitEncoding natBitEncoding) := by
  let shape := projectFirst RawShapeCode.bitEncoding
    (listBitEncoding bitstringEncoding)
  exact ((RawShapeCode.scalarNaturalProgram 2).comp shape).fanout
    ((RawShapeCode.scalarNaturalProgram 3).comp shape)

private theorem rawHeaderCountsProgram_run
    (raw : RawShapeCode) (labels : List (List Bool)) :
    rawHeaderCountsProgram.run (raw, labels) =
      (raw.boundaryCount, raw.circles) := by
  change ((RawShapeCode.scalarNaturalProgram 2).run raw,
    (RawShapeCode.scalarNaturalProgram 3).run raw) = _
  rw [RawShapeCode.scalarNaturalProgram_two,
    RawShapeCode.scalarNaturalProgram_three]

/-- Add the two header counters and compare the sum with binary zero.
For natural counters, this is equivalent to checking each separately. -/
noncomputable def rawClosedCircleFreeProgram :
    Program (RawShapeCode × List (List Bool)) Bool
      rawPayloadEncoding boolBitEncoding := by
  let sum := Structured.add.comp rawHeaderCountsProgram
  let zero := Structured.constant rawPayloadEncoding natBitEncoding 0
  exact Structured.equal.comp (sum.fanout zero)

theorem rawClosedCircleFreeProgram_run
    (raw : RawShapeCode) (labels : List (List Bool)) :
    rawClosedCircleFreeProgram.run (raw, labels) =
      decide (raw.boundaryCount = 0 ∧ raw.circles = 0) := by
  simp [rawClosedCircleFreeProgram, rawHeaderCountsProgram_run,
    Structured.add_run, Structured.equal_run,
    Nat.add_eq_zero_iff]

/-- Standard polynomial-time TM2 for the closed/circle-free header
check on the exact raw-backed numeric labelled-code encoding. -/
noncomputable def mixedNumericPhysicalCodeHeaderProgram :
    Program NumericCode Bool
      (LabelledCode.rawBackedBitEncoding
        (fun _ => natBitEncoding))
      boolBitEncoding where
  run code := decide
    (code.shape.boundaryCount = 0 ∧ code.shape.circles = 0)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := rawPayload)
      (function := fun code : NumericCode => decide
        (code.shape.boundaryCount = 0 ∧ code.shape.circles = 0))
      (raw := rawClosedCircleFreeProgram.outputSize)
    · exact rawPayload_encode
    · intro code
      simpa [rawPayload, RawShapeCode.ofShapeCode] using
        rawClosedCircleFreeProgram_run
          (RawShapeCode.ofShapeCode code.shape)
          (LabelledCode.encodedWords (fun _ => natBitEncoding) code)
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := rawPayload)
      (function := fun code : NumericCode => decide
        (code.shape.boundaryCount = 0 ∧ code.shape.circles = 0))
      (raw := rawClosedCircleFreeProgram.polytime)
    · exact rawPayload_encode
    · intro code
      simpa [rawPayload, RawShapeCode.ofShapeCode] using
        rawClosedCircleFreeProgram_run
          (RawShapeCode.ofShapeCode code.shape)
          (LabelledCode.encodedWords (fun _ => natBitEncoding) code)

/-- The header check tests that the code has no boundary and no circles. -/
@[simp] theorem mixedNumericPhysicalCodeHeaderProgram_run
    (code : NumericCode) :
    mixedNumericPhysicalCodeHeaderProgram.run code =
      decide (code.shape.boundaryCount = 0 ∧
        code.shape.circles = 0) := rfl

end SymPlGH.Bridge
