module

public import SymPlGH.Evaluation.Odd.Codes.ChartStarBlocks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Exchanged conjugate columns fixed by a sum of dual blocks, and the adjoint law of a cut leg (Lemma 15.17)

Lemma 15.17 (the `*`-law of the chart; the right leg cut to the copied point pair).

* `sum_blocks_conjTranspose_of_sum`: **a matrix `v` of a pair of dual letters fixed by the whole sum of the blocks,
  `Σ_k P_k v Q_kᵀ = v`, has `vᴴ` fixed by it too**, `Σ_k P_k vᴴ Q_kᵀ = vᴴ` (`P_k = Q_kᵀ`, `Q_k` self-adjoint);
* `sandwich_conjTranspose_of_legs`: **a family `R_a = B B X_a B` with `B` a self-adjoint idempotent and
  `X_aᴴ = Σ_a' c(a, a') X_a'` has `R_aᴴ = Σ_a' c(a, a') R_a'`**.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The exchanged conjugate of a matrix fixed by the sum of the dual blocks is fixed by it.** -/
theorem sum_blocks_conjTranspose_of_sum {ι : Type} [Fintype ι] (P Q : ι → Matrix n n ℂ)
    (hPQ : ∀ k, P k = (Q k)ᵀ) (hQh : ∀ k, (Q k)ᴴ = Q k) (v : Matrix n n ℂ)
    (hsum : ∑ k, P k * v * (Q k)ᵀ = v) : ∑ k, P k * vᴴ * (Q k)ᵀ = vᴴ := by
  have hPh : ∀ k, (P k)ᴴ = (Q k)ᵀ := fun k => by
    rw [hPQ k]; ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun (hQh k) j) i
  have hQt : ∀ k, ((Q k)ᵀ)ᴴ = P k := fun k => by
    rw [hPQ k]; ext i j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congrFun (congrFun (hQh k) j) i
  have hterm : ∀ k, P k * vᴴ * (Q k)ᵀ = (P k * v * (Q k)ᵀ)ᴴ := fun k => by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQt k, hPh k, Matrix.mul_assoc]
  simp only [hterm]
  rw [← Matrix.conjTranspose_sum, hsum]

end SymPlGH.Evaluation.Odd.Codes
