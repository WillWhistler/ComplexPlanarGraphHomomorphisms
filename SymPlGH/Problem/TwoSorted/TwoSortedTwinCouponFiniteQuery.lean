module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponPositiveCount
public import SymPlGH.Problem.TwoSorted.TwoSortedTwinCouponExactValue
public import SymPlGH.Problem.TwoSorted.TwoSortedCouponCountRecovery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# The completed-residue query on connected coupon support

The paid solver chooses bounded counts at the physical support slots.
The printed graph realizes every completed residue, and one oracle
answer recovers the value after division by the bundle scalar.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators Matrix

variable {field : ExactFieldPresentation} {l r c d : ℕ}
  (D : TwinPhaseCompletionData field l r c d)

private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

/-- Pair the original plane support with the count at each physical
edge, using a positive count on each flagged joining occurrence. -/
def solvedCouponCounts (input : D.CouponSupportInput) :
    CouponCountInput D.couponModulus :=
  ⟨(input.val.2, D.couponPositiveCountProgram.run input),
    (D.couponPositiveCountProgram_exact input).1,
    (D.couponPositiveCountProgram_exact input).2.1⟩

/-- The polynomial-time program sending `input` to `D.solvedCouponCounts input`. -/
def solvedCouponCountsProgram :
    Program D.CouponSupportInput (CouponCountInput D.couponModulus)
      D.couponSupportInputBits (couponCountBits D.couponModulus) :=
  let support := (projectSecond (singleResidueBits D.completedPalette)
    flaggedPlaneInputBits).restrictInput (predicate := D.CouponSupportLaw)
  (support.fanout D.couponPositiveCountProgram).certifyOutput
    (fun input => (D.solvedCouponCounts input).property)

/-- Running `D.solvedCouponCountsProgram` on `input` returns `D.solvedCouponCounts input`. -/
@[simp] theorem solvedCouponCountsProgram_run (input : D.CouponSupportInput) :
    D.solvedCouponCountsProgram.run input = D.solvedCouponCounts input := rfl

end SymPlGH.TwoSorted.TwinPhaseCompletionData
