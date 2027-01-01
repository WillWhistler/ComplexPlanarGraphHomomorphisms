module

public import SymPlGH.Problem.Local.LocalPeriodBalanceClass
public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedResidueCharge

/-!
# Total grades and period balance

For a legal local word, the division in the bundle demand is exact at
each vertex. The balance class therefore depends on the two total
grades and the number of original edge occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

variable {l r : ℕ} {P : Presentation l r}

/-- Residue inputs of the phase-loosened palette. -/
abbrev LocalPeriodInput (R : ResiduePalette P) (period : ℕ) :=
  ResidueInput (R.phaseLoosened period)

/-- The total grade of the left vertices. -/
def FieldedInput.leftGradeTotal (input : FieldedInput P) (R : ResiduePalette P) : ℕ :=
  ∑ v, ((input.leftMarks v).map R.left_grade).sum

/-- The total grade of the right vertices. -/
def FieldedInput.rightGradeTotal (input : FieldedInput P) (R : ResiduePalette P) : ℕ :=
  ∑ v, ((input.rightMarks v).map R.right_grade).sum

/-- The period bundle demand is additive. -/
theorem periodBundleDemand_add (order period : ℕ) {a b : ℤ}
    (allowed : (order.gcd period : ℤ) ∣ a) :
    periodBundleDemand order period (a + b) =
      periodBundleDemand order period a + periodBundleDemand order period b := by
  rw [periodBundleDemand]
  dsimp only
  rw [Int.add_ediv_of_dvd_left allowed, mul_add]
  rfl

/-- The bundle demand of a sum is the sum of the bundle demands. -/
theorem periodBundleDemand_sum {V : Type*} [Fintype V] (order period : ℕ) (difference : V → ℤ)
    (allowed : ∀ v, (order.gcd period : ℤ) ∣ difference v) :
    (∑ v, periodBundleDemand order period (difference v)) =
      periodBundleDemand order period (∑ v, difference v) := by
  simp only [periodBundleDemand, ← Finset.mul_sum, Int.sum_div (fun v _ => allowed v)]

/-- Shifting the degree difference by an integral number of edge
bundles shifts the required bundle count by that same amount. -/
theorem periodBundleDemand_shift (order period : ℕ) (positive : 0 < order)
    (difference copies : ℤ) (allowed : (order.gcd period : ℤ) ∣ difference) :
    (periodBundleDemand order period (difference + (period : ℤ) * copies) :
      ZMod (reducedShoreOrder order period)) =
    (periodBundleDemand order period difference + copies : ℤ) := by
  have hpdvd : (order.gcd period : ℤ) ∣ (period : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right order period
  have hallowed := dvd_add allowed (dvd_mul_of_dvd_left hpdvd copies)
  have hbase := (periodBundleDemand_dvd_iff order period positive difference
    (periodBundleDemand order period difference) allowed).mp (by simp)
  have h := (periodBundleDemand_dvd_iff order period positive
    (difference + (period : ℤ) * copies) (periodBundleDemand order period difference + copies)
    hallowed).mpr (by
      convert hbase using 1
      ring)
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr h

/-- Modulo a divisor of the reduced shore order, shifting the difference by `period` times `copies`
    adds `copies` to the period bundle demand. -/
theorem periodBundleDemand_shift_reduce (order period M : ℕ) (positive : 0 < order)
    (dvd : M ∣ reducedShoreOrder order period)
    (difference copies : ℤ) (allowed : (order.gcd period : ℤ) ∣ difference) :
    (periodBundleDemand order period (difference + (period : ℤ) * copies) : ZMod M) =
      (periodBundleDemand order period difference + copies : ℤ) := by
  simpa only [map_intCast] using congrArg (ZMod.castHom dvd (ZMod M))
    (periodBundleDemand_shift order period positive difference copies allowed)

/-- The period divides the left total difference. -/
theorem FieldedInput.leftTotalDifference_dvd (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) (law : (R.phaseLoosened period).Law input) :
    (R.leftOrder.gcd period : ℤ) ∣ (input.leftGradeTotal R : ℤ) - (input.graph.val.edges.length : ℤ) := by
  rw [← input.graph.val.sum_leftDegree (Classical.choose input.graph.property),
    FieldedInput.leftGradeTotal, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun v _ => R.phaseLoosened_leftDifference_dvd period input law v)

/-- The period divides the right total difference. -/
theorem FieldedInput.rightTotalDifference_dvd (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) (law : (R.phaseLoosened period).Law input) :
    (R.rightOrder.gcd period : ℤ) ∣ (input.rightGradeTotal R : ℤ) - (input.graph.val.edges.length : ℤ) := by
  rw [← input.graph.val.sum_rightDegree (Classical.choose input.graph.property),
    FieldedInput.rightGradeTotal, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun v _ => R.phaseLoosened_rightDifference_dvd period input law v)

/-- Under the loosened phase law, the period balance class is the left period demand of the left
    grade total minus the edge count, minus the right period demand of the right grade total minus
    the edge count. -/
theorem FieldedInput.periodBalanceClass_eq_totals (input : FieldedInput P) (R : ResiduePalette P)
    (period : ℕ) (law : (R.phaseLoosened period).Law input) :
    input.periodBalanceClass R period =
      (periodBundleDemand R.leftOrder period
        ((input.leftGradeTotal R : ℤ) - input.graph.val.edges.length) -
       periodBundleDemand R.rightOrder period
        ((input.rightGradeTotal R : ℤ) - input.graph.val.edges.length) : ℤ) := by
  unfold FieldedInput.periodBalanceClass FieldedInput.leftPeriodDemand FieldedInput.rightPeriodDemand
  rw [periodBundleDemand_sum _ _ _ (R.phaseLoosened_leftDifference_dvd period input law),
    periodBundleDemand_sum _ _ _ (R.phaseLoosened_rightDifference_dvd period input law)]
  simp only [Finset.sum_sub_distrib, ← Nat.cast_sum,
    FieldedInput.leftGradeTotal, FieldedInput.rightGradeTotal,
    input.graph.val.sum_leftDegree (Classical.choose input.graph.property),
    input.graph.val.sum_rightDegree (Classical.choose input.graph.property)]

end SymPlGH.TwoSorted
