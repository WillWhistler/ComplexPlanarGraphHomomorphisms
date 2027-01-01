module

public import SymPlGH.Problem.SecondStarReadoutFrame
public import SymPlGH.Problem.SignedStarReadout

/-!
# Bundled arms of the second star readout

Even centres are universal stars and odd centres are their
conjugates. The two ports have degree the period, and every other
left vertex has twice that degree.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SecondStarReadout

open scoped BigOperators Matrix

/-- Whether a centre is positive: the even-numbered centres. -/
def positiveCentre (c : Centre) : Bool := decide (c.val % 2 = 0)

/-- The literal multiplicities for the star and its conjugate. -/
def armCopies (period : ℕ) (c : Centre) (a : Slot) : ℕ :=
  if positiveCentre c then universalStarCopies period a else (![1, period - 2, 1] : Slot → ℕ) a

/-- The number of copies of a numbered edge of the frame. -/
def copies (period : ℕ) (e : Fin frameCode.edges.length) : ℕ :=
  let a := edgeNumber.symm e
  armCopies period a.1 a.2

/-- The two wheels with the original block on each edge occurrence. -/
def plane (period : ℕ) : PlaneInput :=
  framePlane.replicateEdgeOccurrences (copies period)

private theorem leftDegree_eq_sum (period : ℕ) (v : Row) :
    (plane period).val.leftDegree v =
      ∑ a : Arm, if armRow a.1 a.2 = v then armCopies period a.1 a.2 else 0 := by
  refine (frameCode.leftDegree_replicateEdgeOccurrences (copies period) v).trans ?_
  rw [Finset.sum_filter, ← edgeNumber.sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fin.val_inj]

private theorem rightDegree_eq_sum (period : ℕ) (c : Centre) :
    (plane period).val.rightDegree c = ∑ a : Slot, armCopies period c a := by
  refine (frameCode.rightDegree_replicateEdgeOccurrences (copies period) c).trans ?_
  rw [Finset.sum_filter, ← edgeNumber.sum_comp]
  simp only [frameCode_get, copies, Equiv.symm_apply_apply, Fin.val_inj, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp

/-- For `period ≥ 2`, a row of the second-star readout plane has degree `period` if it is one of
    the first two rows, and `2 * period` otherwise. -/
theorem leftDegree (period : ℕ) (large : 2 ≤ period) (v : Row) :
    (plane period).val.leftDegree v = if v.val < 2 then period else 2 * period := by
  rw [leftDegree_eq_sum, Fintype.sum_prod_type]
  fin_cases v <;> simp [Fin.sum_univ_succ, armRow, armCopies, positiveCentre, universalStarCopies] <;> omega

/-- For `period ≥ 2`, a centre of the second-star readout plane has degree `2 * period` if it is
    positive, and `period` otherwise. -/
theorem rightDegree (period : ℕ) (large : 2 ≤ period) (c : Centre) :
    (plane period).val.rightDegree c = if positiveCentre c then 2 * period else period := by
  rw [rightDegree_eq_sum, Fin.sum_univ_three]
  by_cases positive : positiveCentre c = true <;> simp [armCopies, universalStarCopies, positive] <;> omega

/-- An actual unmarked binary of the original residue palette. -/
def residueGadget {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
    (period : ℕ) (large : 2 ≤ period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) : ResidueBoundaryGadget R (fun _ : Fin 2 => false) where
  input := noFieldsInput P (plane period)
  ports := ports
  typed := fun _ => rfl
  ordered := framePlane_ordered.replicateEdgeOccurrences framePlane (copies period)
  legal := by
    constructor
    · intro v _
      change Row at v
      change 0 % R.leftOrder = (plane period).val.leftDegree v % R.leftOrder
      rw [leftDegree period large, Nat.zero_mod]
      split
      · exact (Nat.mod_eq_zero_of_dvd leftPeriod).symm
      · exact (Nat.mod_eq_zero_of_dvd (leftPeriod.mul_left 2)).symm
    · intro c _
      change Centre at c
      change 0 % R.rightOrder = (plane period).val.rightDegree c % R.rightOrder
      rw [rightDegree period large, Nat.zero_mod]
      split
      · exact (Nat.mod_eq_zero_of_dvd (rightPeriod.mul_left 2)).symm
      · exact (Nat.mod_eq_zero_of_dvd rightPeriod).symm

end SymPlGH.TwoSorted.SecondStarReadout
