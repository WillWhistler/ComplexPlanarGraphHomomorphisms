module

public import SymPlGH.Core.ProjectionProductChart

/-!
# Twisted multiplication in an ordered projection chart
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH

open Matrix
open scoped Classical Matrix

variable {I A B : Type*} [Fintype A] [Fintype B]

/-- The equality of the two charts expands a left-first corner
in the right-first order. -/
theorem projectionProductChart_reorder (s : ℂ) (live : s ≠ 0)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ) [Fintype I]
    (W : Matrix (B × A) (A × B) ℂ)
    (changeChart : projectionProductChart s Q P * W = projectionProductChart s P Q)
    (a : A) (b : B) :
    P a * Q b = ∑ u : B × A, W u (a,b) • (Q u.1 * P u.2) := by
  ext i j
  have read := congrArg (fun M : Matrix (I × I) (A × B) ℂ => M (j,i) (a,b)) changeChart
  change (∑ u : B × A, (s * (Q u.1 * P u.2 : Matrix I I ℂ) i j) * W u (a,b)) =
    s * (P a * Q b : Matrix I I ℂ) i j at read
  apply mul_left_cancel₀ live
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  simpa only [mul_assoc, mul_comm (W _ (a,b))] using read.symm

/-- The twisted product in the original ordered coordinates.
One coefficient crosses the two middle projections, and both
outer projections retain their original labels. -/
theorem projectionProductChart_cornerProduct [Fintype I]
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ)
    (W : Matrix (B × A) (A × B) ℂ)
    (reorder : ∀ a b, P a * Q b = ∑ u : B × A, W u (a,b) • (Q u.1 * P u.2))
    (mulP : ∀ a a', P a * P a' = if a = a' then P a else 0)
    (mulQ : ∀ b b', Q b * Q b' = if b = b' then Q b else 0)
    (a a' : A) (b b' : B) :
    (Q b * P a) * (Q b' * P a') = W (b,a') (a,b') • (Q b * P a') := by
  have keep (u : B × A) : Q b * (Q u.1 * P u.2) * P a' =
      if u = (b,a') then Q b * P a' else 0 := by
    rcases u with ⟨c,d⟩
    calc
      _ = (Q b * Q c) * (P d * P a') := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [mulQ, mulP]
        by_cases hc : c = b
        · subst c
          by_cases hd : d = a' <;> simp [hd]
        · simp [hc, Ne.symm hc]
  calc
    _ = Q b * (P a * Q b') * P a' := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [reorder, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul, keep, smul_ite, smul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end SymPlGH
