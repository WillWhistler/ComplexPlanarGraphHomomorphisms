module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponMultibaseProgram
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponMultibaseMoments
public import SymPlGH.Reduction.StructuredFiniteQuery

/-! Counted pure-phase coupons from stretched ordinary graph queries. -/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {field : ExactFieldPresentation} {l r c d bound : ℕ}
    (D : TwinPhaseCompletionData field l r c d)

private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

end SymPlGH.TwoSorted.TwinPhaseCompletionData
