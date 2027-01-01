module

public import SymPlGH.Evaluation.Odd.States.CapSteps

/-!
# A map on the middle factor vanishes on a state by a trace test

See Section 15. For a state `t` on `A × B × C` and a matrix `K` on the middle factor, the
state `(1_A ⊗ K ⊗ 1_C) t` vanishes exactly when `Tr(M_t Kᴴ K)` does, `M_t` the reduced operator of
`t` on `B` (`midApply_eq_zero_iff`). So whether a map acting on a bounded middle factor kills a state
is a function of the reduced operator of the state on that factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.States

open Matrix SymPlGH.Evaluation.Odd.Overlap

variable {A B B' C : Type} [Fintype A] [Fintype B] [Fintype B'] [Fintype C]

/-- The state `(1_A ⊗ K ⊗ 1_C) t`. -/
def midApply (K : Matrix B' B ℂ) (t : A × B × C → ℂ) : A × B' × C → ℂ :=
  fun p => ∑ b, K p.2.1 b * t (p.1, b, p.2.2)

/-- **The squared norm of `(1 ⊗ K ⊗ 1) t` is `Tr(M_t Kᴴ K)`.** -/
theorem midApply_norm_eq_trace (K : Matrix B' B ℂ) (t : A × B × C → ℂ) :
    ∑ p, midApply K t p * star (midApply K t p) = (reducedOperator t * (Kᴴ * K)).trace := by
  simp only [midApply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, reducedOperator,
    Matrix.of_apply, conjTranspose_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type]
  -- both sides are one sum over `a, c, b', b, b₂`
  simp only [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x.2.2.2.2, x.2.2.2.1, x.2.1, x.1, x.2.2.1))
    (fun y => (y.2.2.2.1, y.2.2.1, y.2.2.2.2, y.2.1, y.1))
    (by simp) (by simp) (by intro x _; rfl) (by intro y _; rfl) ?_
  intro x _
  ring

/-- **`(1 ⊗ K ⊗ 1) t` vanishes exactly when `Tr(M_t Kᴴ K)` does.** -/
theorem midApply_eq_zero_iff (K : Matrix B' B ℂ) (t : A × B × C → ℂ) :
    midApply K t = 0 ↔ (reducedOperator t * (Kᴴ * K)).trace = 0 := by
  rw [← midApply_norm_eq_trace, sum_mul_star_eq_zero_iff]

end SymPlGH.Evaluation.Odd.States
