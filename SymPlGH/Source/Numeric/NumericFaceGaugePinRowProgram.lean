module

public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Source-paid identity-pin row

For a fixed face-gauge language, the pin label is fixed. The supplied
base-variable ID becomes its singleton scope. The row is serialized
under the public raw-constraint encoding.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev NumericFaceGaugePinRowProgram.N := natBitEncoding
open NumericFaceGaugePinRowProgram
abbrev NumericFaceGaugePinRowProgram.LN := listBitEncoding N
abbrev NumericFaceGaugePinRowProgram.PairEncoding := prodBitEncoding N LN

/-- Print the fixed identity-pin label with a singleton numeric scope. -/
noncomputable def numericFaceGaugePinRowProgram
    (pinLabel : ℕ) :
    Program ℕ RawConstraint N RawConstraint.bitEncoding := by
  let label : Program ℕ ℕ N N :=
    constant N N pinLabel
  let scope : Program ℕ (List ℕ) N LN :=
    singletonFramedList N
  let fields : Program ℕ (ℕ × List ℕ) N PairEncoding :=
    label.fanout scope
  have hencode (index : ℕ) :
      RawConstraint.bitEncoding.encode
          (RawConstraint.deserialise (fields.run index)) =
        PairEncoding.encode (fields.run index) := by
    rfl
  exact {
    run := fun index => RawConstraint.deserialise (fields.run index)
    outputSize := PolynomialOutputSize.transport_encoding
      id (fun index => RawConstraint.deserialise
        (fields.run index))
      (fun _ => rfl) hencode fields.outputSize
    polytime := PolytimeComputable.transport_encoding
      id (fun index => RawConstraint.deserialise
        (fields.run index))
      (fun _ => rfl) hencode fields.polytime }

/-- Running `numericFaceGaugePinRowProgram` on `index` returns `⟨pinLabel, [index]⟩`. -/
@[simp] theorem numericFaceGaugePinRowProgram_run
    (pinLabel index : ℕ) :
    (numericFaceGaugePinRowProgram pinLabel).run index =
      ⟨pinLabel, [index]⟩ :=
  rfl

end SymPlGH.Source
