module

public import SymPlGH.Problem.TwoSorted.TwoSortedCouponAmplitudeProgram
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivAssignmentCandidates
public import SymPlGH.Statement.FieldListDotProductProgram
public import SymPlGH.Statement.LagrangeRecoveryVectorProgram

/-!
# Candidate products of the fixed coupon amplitude table

The physical support pays for a uniform bound on the number of
coupons. The candidate grid enumerates every bounded product of the
fixed table's entries and removes collisions in the exact field.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

abbrev U_twoSortedCouponMultibaseProgram := unaryNatBitEncoding
abbrev N_twoSortedCouponMultibaseProgram := natBitEncoding
private abbrev ValueBits (field : ExactFieldPresentation) :=
  valueBitEncoding field.toValueCodecPresentation

def couponProductBoundProgram (bound : ℕ) :
    Program (CouponCountInput bound) ℕ (couponCountBits bound) U_twoSortedCouponMultibaseProgram := by
  let paid := (projectSecond flaggedPlaneInputBits (listBitEncoding N_twoSortedCouponMultibaseProgram)).restrictInput
    (predicate := fun input =>
      input.2.length = input.1.val.1.val.edges.length ∧ ∀ n ∈ input.2, n ≤ bound)
  let size := (framedListLengthUnary N_twoSortedCouponMultibaseProgram).comp paid
  exact mulUnary.comp ((constant (couponCountBits bound) U_twoSortedCouponMultibaseProgram bound).fanout size)

/-- Print the exact distinct nonzero candidate product row. -/
def couponAmplitudeCandidatesProgram (field : ExactFieldPresentation) {c d : ℕ}
    (bound : ℕ) (table : Fin c → Fin d → field.K) :
    Program (CouponCountInput bound) (List field.K) (couponCountBits bound)
      (listBitEncoding field.toValueCodecPresentation.bitEncoding) :=
  (field.toValueCodecPresentation.distinctNonzeroCandidateProductsProgram (matrixEntryRow table)).comp
    (couponProductBoundProgram bound)

/-- The candidate frames themselves pay for every stretched query and
for the corresponding exact scalar powers. -/
def couponAmplitudeCandidateBudgetProgram (field : ExactFieldPresentation) {c d : ℕ}
    (bound : ℕ) (table : Fin c → Fin d → field.K) :
    Program (CouponCountInput bound) ℕ (couponCountBits bound) U_twoSortedCouponMultibaseProgram :=
  (framedListLengthUnary field.toValueCodecPresentation.bitEncoding).comp
    (couponAmplitudeCandidatesProgram field bound table)

/-- The candidate budget is the number of amplitude candidates. -/
@[simp] theorem couponAmplitudeCandidateBudgetProgram_run (field : ExactFieldPresentation)
    {bound c d : ℕ} (table : Fin c → Fin d → field.K) (input : CouponCountInput bound) :
    (couponAmplitudeCandidateBudgetProgram field bound table).run input =
      ((couponAmplitudeCandidatesProgram field bound table).run input).length := rfl

end SymPlGH.TwoSorted
