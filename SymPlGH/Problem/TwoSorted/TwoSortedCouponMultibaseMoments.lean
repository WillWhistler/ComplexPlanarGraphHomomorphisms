module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountRecovery
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Statement.LagrangeSamplePolynomialCorrect
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Roots
public import SymPlGH.Reduction.FixedFieldMomentPencil
public import SymPlGH.Core.Finite.FiniteCandidateMomentRecovery
public import SymPlGH.Statement.FieldListDotProductProgram
public import Mathlib.Basic.Real.Basic

/-!
# Interpolation for multibase coupon amplitudes

All coupon factors at one colouring contribute one product of the
selected amplitude entries. Stretching the ordinary bundles turns
that product into a power-moment node. The first moments recover
the grouped colouring weights, with a single factor of the product
removed by exact division.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH.Core SymPlGH.Statement
open scoped BigOperators

/-- Colourings of the left and right vertices of a coupon count input. -/
abbrev CouponCountInput.Colouring {bound : ℕ} (input : CouponCountInput bound) (l r : ℕ) :=
  (Fin input.val.1.val.1.val.leftVertices → Fin l) ×
    (Fin input.val.1.val.1.val.rightVertices → Fin r)

namespace TwinPhaseCompletionData

variable {field : ExactFieldPresentation} {l r c d bound : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
