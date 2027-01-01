module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponAmplitudeProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountRecovery
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Statement.LagrangeSamplePolynomialCorrect
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Roots
public import SymPlGH.Reduction.StructuredFiniteQuery

/-!
# Phase coupons by fixed-field interpolation

The polynomial is recovered from the actual ordered bundle queries.
The level cap determines the number of samples and the phase period
determines every bundle width.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {field : ExactFieldPresentation} {l r c d bound : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
