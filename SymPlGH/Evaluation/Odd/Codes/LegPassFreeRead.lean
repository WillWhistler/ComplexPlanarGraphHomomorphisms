module

public import SymPlGH.Evaluation.Odd.Codes.PinReadAction

/-!
# A leg after a passage, read at one pin on a free input (Lemma 15.17)

Lemma 15.17 (the turned action: the host passes `Wᵛ`, then acts by the right leg of the chart).

For pin-diagonal readings `Lg` of a leg `Wᵛ H → Wᵛ` and `Fm` of a passage `H Wᵛ → Wᵛ H`, the reading of the composite
at the pin `t` on a free input `v` of `H` is the sum over the coordinates `a` of `H` of the leg read at `a` times the
row block of the passage from `v` to `a` (`legPass_read_eq`). This is the free-input form of `stateLegRead_eq`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix

variable {P Wo Zm Zin Hc Fq : Type} [Fintype P] [Fintype Zm] [Fintype Hc] [Fintype Fq] [Fintype Wo]

/-- **A leg after a passage, read at one pin on a free input**:
`(Lg Fm)_t(o | v, i) = Σ_a Σ_j Lg_t(o | j, a) Fm_t(j, a | v, i)`. -/
theorem legPass_read_eq (Lg : Matrix (P × Wo) (P × Zm) ℂ) (Fm : Matrix (P × Zm) (P × Zin) ℂ) (A2 : Zin ≃ Hc × Wo)
    (A3 : Zm ≃ Wo × Hc) (e : Fq ≃ Wo) (hLg : ∀ p p' u w, p ≠ p' → Lg (p, u) (p', w) = 0) (t : P) (v : Hc) :
    (Matrix.of fun o i => (Lg * Fm) (t, e o) (t, A2.symm (v, e i))) =
      ∑ a, (Matrix.of fun o j => Lg (t, e o) (t, A3.symm (e j, a))) *
        Matrix.of fun j i => Fm (t, A3.symm (e j, a)) (t, A2.symm (v, e i)) := by
  ext o i
  rw [Matrix.sum_apply]
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t (fun p _ hp => Finset.sum_eq_zero fun u _ => by
    rw [hLg t p _ _ (Ne.symm hp), zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [← Equiv.sum_comp A3.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (Equiv.sum_comp e (fun x =>
    Lg (t, e o) (t, A3.symm (x, a)) * Fm (t, A3.symm (x, a)) (t, A2.symm (v, e i)))).symm

/-- A matrix fixed by block pinching against orthogonal idempotents ends in the block it starts in:
`X D_p = D_p X D_p`. -/
theorem diag_leg_right {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y] (D : I → Matrix Y Y ℂ)
    (X : Matrix Y Y ℂ) (hd : ∀ p, D p * D p = D p) (ho : ∀ i p, i ≠ p → D i * D p = 0)
    (hx : ∑ i, D i * X * D i = X) (p : I) :
    X * D p = D p * X * D p := by
  calc
    X * D p = (∑ i, D i * X * D i) * D p := congrArg (· * D p) hx.symm
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_eq_single p, Matrix.mul_assoc (D p * X), hd]
      · intro i _ hi
        rw [Matrix.mul_assoc (D i * X), ho i p hi, Matrix.mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h

/-- **A combination of legs after the rows of a passage factors through the passed coordinates**: if the rows satisfy
`Σ_i c_i M_(i, b) = Σ_k V_(b k) S_k`, then `Σ_i c_i Σ_b X_b M_(i, b) = Σ_k (Σ_b V_(b k) X_b) S_k`. -/
theorem sum_factor_row {I B Kc Y : Type} [Fintype I] [Fintype B] [Fintype Kc] [Fintype Y] (c : I → ℂ)
    (X : B → Matrix Y Y ℂ) (M : I → B → Matrix Y Y ℂ) (V : B → Kc → ℂ) (S : Kc → Matrix Y Y ℂ)
    (hrow : ∀ b, ∑ i, c i • M i b = ∑ k, V b k • S k) :
    ∑ i, c i • ∑ b, X b * M i b = ∑ k, (∑ b, V b k • X b) * S k := by
  have e1 : ∑ i, c i • ∑ b, X b * M i b = ∑ b, X b * ∑ i, c i • M i b := by
    simp only [Finset.smul_sum, Matrix.mul_sum, Matrix.mul_smul]
    exact Finset.sum_comm
  rw [e1]
  simp only [hrow, Matrix.mul_sum, Matrix.mul_smul, Finset.sum_mul, Matrix.smul_mul]
  exact Finset.sum_comm

end SymPlGH.Evaluation.Odd.Codes
