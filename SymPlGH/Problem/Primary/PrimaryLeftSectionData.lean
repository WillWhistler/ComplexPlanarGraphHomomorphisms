module

public import SymPlGH.Problem.Primary.PrimaryOddSectionQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeMoments
public import SymPlGH.Problem.Primary.PrimaryBundlePublicReduction
public import SymPlGH.Problem.GridCoreInvertibility
public import SymPlGH.Problem.Ordered.OrderedMomentSplitWeights
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
/-!
# The exact data of a left power-factor section

The retained left colours keep their original phases. The right
phase includes the fixed factor evaluated at the fixed left
label. Summing that phase gives the original weighted moment of
each merged column class, with all cancellations retained.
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
  (sector : Fin m) (number : Fin s ≃ {i // D.leftFactorLabel row i = sector})
  (retainedPeriod discardedPeriod : ℕ) (discardedPositive : 0 < discardedPeriod)
  (outerRoots : ∀ i j, A i j ^ discardedPeriod = 1)

/-- Restrict the left shore physically and absorb the fixed factor
row into the original right phases. -/
def leftFactorSectionData : TwinPhaseCompletionData F s r n n where
  leftClass i := (row (D.leftClass (number i).val)).2
  rightClass j := (column (D.rightClass j)).2
  core := C
  leftPhase i := D.leftPhase (number i).val
  rightPhase j := A sector (D.rightFactorLabel column j) * D.rightPhase j
  period := D.period * discardedPeriod
  period_pos := Nat.mul_pos D.period_pos discardedPositive
  leftPhase_pow i := by rw [pow_mul, D.leftPhase_pow, one_pow]
  rightPhase_pow j := by
    rw [mul_pow, pow_mul (D.rightPhase j), D.rightPhase_pow, one_pow, mul_one,
      Nat.mul_comm D.period discardedPeriod, pow_mul, outerRoots, one_pow]
  couponExponent := retainedPeriod

local notation "S" => D.leftFactorSectionData A C row column sector number retainedPeriod discardedPeriod discardedPositive outerRoots

end SymPlGH.TwoSorted.TwinPhaseCompletionData
