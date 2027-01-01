module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram

/-!
# Exact central cut from a rational inequality

The coefficient row is retained. The new bound is its exact dot
product with the supplied rational center, so the center lies on the
printed hyperplane.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalCenteredCutProgram.Q := ratBitEncoding
open RationalCenteredCutProgram
abbrev RationalCenteredCutProgram.QL := listBitEncoding Q
abbrev RationalCenteredCutProgram.Row := prodBitEncoding QL Q
abbrev RationalCenteredCutProgram.Input := prodBitEncoding Row QL

/-- Replace a rational inequality bound by the row's exact value at a
physically framed rational center. -/
noncomputable def rationalCenteredCutProgram :
    Program ((List ℚ × ℚ) × List ℚ)
      (List ℚ × ℚ) Input Row := by
  let row := projectFirst Row QL
  let coefficients := (projectFirst QL Q).comp row
  let vector := projectSecond Row QL
  let centerValue := rationalDotProductProgram.comp
    (coefficients.fanout vector)
  exact coefficients.fanout centerValue

/-- The program keeps the coefficient row and replaces the bound by its dot product with the
    center. -/
@[simp] theorem rationalCenteredCutProgram_run
    (coefficients : List ℚ) (rhs : ℚ)
    (center : List ℚ) :
    rationalCenteredCutProgram.run
        ((coefficients, rhs), center) =
      (coefficients,
        rationalDotProductProgram.run
          (coefficients, center)) := rfl

end SymPlGH.Complexity.Structured
