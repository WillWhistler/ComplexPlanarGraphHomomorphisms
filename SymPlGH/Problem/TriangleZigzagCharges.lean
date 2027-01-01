module

public import SymPlGH.Problem.SignedStarGraph
public import Mathlib.Data.Int.ModEq

/-!
# Degrees in the triangle zigzag

The three column phases specify signed exponents at consecutive rows.
At both shores their sums vanish. Reduction modulo the entry period
turns each occurrence into a nonnegative parallel bundle and keeps
the interior degree divisible by the period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

/-- At phases zero, one and two the columns use the three indicated
signed triples in predecessor, current, successor order. -/
def triangleZigzagArms (phase : Fin 3) : Fin 3 → ℤ :=
  (![![1, 1, -2], ![-2, 4, -2], ![-2, 1, 1]] : Fin 3 → Fin 3 → ℤ) phase

/-- The signed arms of the three columns sum to zero. -/
theorem triangleZigzagArms_columnSum (phase : Fin 3) :
    triangleZigzagArms phase 0 + triangleZigzagArms phase 1 + triangleZigzagArms phase 2 = 0 := by
  fin_cases phase <;> decide

/-- A row receives the first arm of the next column, the middle arm
of its own column, and the last arm of the preceding column. -/
theorem triangleZigzagArms_rowSum (phase : Fin 3) :
    triangleZigzagArms (phase + 1) 0 + triangleZigzagArms phase 1 + triangleZigzagArms (phase + 2) 2 = 0 := by
  fin_cases phase <;> decide

/-- A signed arm is read by its canonical nonnegative multiplicity. -/
def triangleZigzagCopies (period : ℕ) (phase arm : Fin 3) : ℕ :=
  (triangleZigzagArms phase arm % (period : ℤ)).toNat

private theorem triangleZigzagCopies_modEq (period : ℕ) (positive : 0 < period) (phase arm : Fin 3) :
    (triangleZigzagCopies period phase arm : ℤ) ≡ triangleZigzagArms phase arm [ZMOD (period : ℤ)] := by
  unfold triangleZigzagCopies
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast positive.ne'))]
  exact Int.mod_modEq _ _

/-- The column degree of the triangle zigzag is divisible by the period. -/
theorem triangleZigzagCopies_columnDegree (period : ℕ) (positive : 0 < period) (phase : Fin 3) :
    period ∣ ∑ i, triangleZigzagCopies period phase i := by
  have h := ((triangleZigzagCopies_modEq period positive phase 0).add
    (triangleZigzagCopies_modEq period positive phase 1)).add
    (triangleZigzagCopies_modEq period positive phase 2)
  rw [triangleZigzagArms_columnSum, Int.modEq_zero_iff_dvd] at h
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_zero, add_zero]
  rw [← add_assoc]
  exact_mod_cast h

/-- The row degree of the triangle zigzag is divisible by the period. -/
theorem triangleZigzagCopies_rowDegree (period : ℕ) (positive : 0 < period) (phase : Fin 3) :
    period ∣ triangleZigzagCopies period (phase + 1) 0 + triangleZigzagCopies period phase 1 +
      triangleZigzagCopies period (phase + 2) 2 := by
  have h := ((triangleZigzagCopies_modEq period positive (phase + 1) 0).add
    (triangleZigzagCopies_modEq period positive phase 1)).add
    (triangleZigzagCopies_modEq period positive (phase + 2) 2)
  rw [triangleZigzagArms_rowSum, Int.modEq_zero_iff_dvd] at h
  exact_mod_cast h

end SymPlGH.TwoSorted
