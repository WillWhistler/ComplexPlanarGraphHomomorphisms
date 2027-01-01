module

public import SymPlGH.Evaluation.Odd.Record.CarriedTraceRightBlocks
public import SymPlGH.Evaluation.Odd.Structure.OpenedReader

/-!
# The right traces at the block units from the traces of the carried fibres (Lemma 15.17)

Lemma 15.17 (the right trace is the counit times the normalization; at a block of `R` of size `d` the right
multiplicity is `ρ d`).

Let a place `Θ = Σ_h Z_h ⊗ ρ_h` be carried by the passage `c` to `c Θ cᴴ = Σ_h' F_h' ⊗ L_h'`. If the carried fibres
have the traces `tr F_h' = d a_h'` and the weights `a` expand the identity, `Σ_h' a_h' L_h' = 1`, then the place has
right trace `d tr E` against the inverse passage of every `E`: `Σ_h tr((Z_h ⊗ ρ_h) cᴴ (1 ⊗ E) c) = d tr E`
(`rightTrace_of_carriedTraces`). No form of the inverse passage of `E` is used, so the block units of the reference
may be moved to non-central elements; the right count is the counit trace of the carried fibres. A weighted sum of
right multiplications that is the identity is the right multiplication by the unit, so the same weights expand the
identity by left multiplications (`sum_smul_leftMulM_eq_one`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {K Y H H' : Type} [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y] [Fintype H] [Fintype H']

/-- **Weights expanding the identity by right multiplications expand it by left multiplications**: for a product with a
left unit `u` (`Σ_a u_a m_i(a, b) = [i = b]`), `Σ_h a_h R(w_h) = 1` gives `Σ_h a_h L(w_h) = 1`, both being the
multiplications by `Σ_h a_h w_h = u`. -/
theorem sum_smul_leftMulM_eq_one {G : Type} [Fintype G] [DecidableEq G] (m : Matrix G (G × G) ℂ) (u : G → ℂ)
    (hu : ∀ i b, ∑ a, u a * m i (a, b) = if i = b then 1 else 0) (a : H' → ℂ) (w : H' → G → ℂ)
    (h : ∑ h', a h' • rightMulM m (w h') = 1) : ∑ h', a h' • leftMulM m (w h') = 1 := by
  set v : G → ℂ := ∑ h', a h' • w h'
  have hr : rightMulM m v = 1 := by
    rw [← h]
    ext i j
    simp only [rightMulM, v, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hv : v = u := by
    funext i
    have e : (rightMulM m v *ᵥ u) i = v i := by
      simp only [rightMulM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ s, ∑ k, m i (k, s) * v s * u k = v s * ∑ k, u k * m i (k, s) := fun s => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [this, hu, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← e, hr, Matrix.one_mulVec]
  have hl : leftMulM m v = 1 := by
    rw [hv]
    ext i b
    simp only [leftMulM, Matrix.of_apply, Matrix.one_apply]
    rw [← hu i b]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← hl]
  ext i j
  simp only [leftMulM, v, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SymPlGH.Evaluation.Odd.Record
