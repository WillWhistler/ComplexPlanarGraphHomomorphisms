module

public import SymPlGH.Problem.Primary.PrimaryOddSectionQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments
public import SymPlGH.Problem.Primary.PrimaryBundlePublicReduction
public import SymPlGH.Problem.GridCoreInvertibility
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
/-!
# The exact data of a right power-factor section

The retained right colours keep their phases. The left phases
absorb the fixed column of the fixed factor table. The quotient,
moments and paid query all use the original right fibre.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.GHStatement
open scoped BigOperators Matrix

variable {F : ExactFieldPresentation} {l r q m n s : ℕ}
  (D : TwinPhaseCompletionData F l r q q)
  (A : Fin m → Fin m → F.K) (C : Fin n → Fin n → F.K)
  (row column : Fin q ≃ Fin m × Fin n)
  (sector : Fin m) (number : Fin s ≃ {j // D.rightFactorLabel column j = sector})
  (retainedPeriod discardedPeriod : ℕ) (discardedPositive : 0 < discardedPeriod)
  (outerRoots : ∀ i j, A i j ^ discardedPeriod = 1)

/-- Restrict the original right colours with the fixed character
column included in the original left phase. -/
def rightFactorSectionData : TwinPhaseCompletionData F l s n n where
  leftClass i := (row (D.leftClass i)).2
  rightClass j := (column (D.rightClass (number j).val)).2
  core := C
  leftPhase i := A (D.leftFactorLabel row i) sector * D.leftPhase i
  rightPhase j := D.rightPhase (number j).val
  period := D.period * discardedPeriod
  period_pos := Nat.mul_pos D.period_pos discardedPositive
  leftPhase_pow i := by
    rw [mul_pow, pow_mul (D.leftPhase i), D.leftPhase_pow, one_pow, mul_one,
      Nat.mul_comm D.period discardedPeriod, pow_mul, outerRoots, one_pow]
  rightPhase_pow j := by rw [pow_mul, D.rightPhase_pow, one_pow]
  couponExponent := retainedPeriod

local notation "S" => D.rightFactorSectionData A C row column sector number retainedPeriod discardedPeriod discardedPositive outerRoots

end SymPlGH.TwoSorted.TwinPhaseCompletionData
