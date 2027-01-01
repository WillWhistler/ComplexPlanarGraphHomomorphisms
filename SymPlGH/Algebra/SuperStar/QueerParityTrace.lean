module

public import SymPlGH.Algebra.SuperStar.SuperDiagonalUnitsTyped

/-!
# Graded blocks of queer type have as many even as odd coordinates

Section 17 (type Q); Lemma 15.21. When every graded block of a finite `*`-superalgebra
has dimension `2 B²`, each block is `p_l + γ p_l` for a central projection `p_l` with `p_l (γ p_l) = 0`
(`exists_queerBlock`); the sum `p = Σ_l p_l` is a central projection with `p (γ p) = 0` and `p + γ p = 1`, so the
parity has trace zero (`EvenBlocks.trace_γ_eq_zero_of_queer`, by `trace_γ_eq_zero_of_queer`). For coordinates in
which the parity is `+1` on `m` coordinates and `-1` on `m'`, the trace is `m - m'`, so `m = m'`
(`card_eq_of_trace_γ_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix SymPlGH.Algebra.Super

variable {A : FinSuperStarAlgebra}

/-- **The parity has trace zero when every graded block is of queer type.** -/
theorem EvenBlocks.trace_γ_eq_zero_of_queer (Z : A.EvenBlocks) {B : ℕ} (hB : 0 < B)
    (hk : ∀ l, Z.k l = 2 * B ^ 2) : A.γ.trace = 0 := by
  choose p hpc hpp _hps horth hsum _f _hf using fun l => exists_queerBlock Z l hB (hk l)
  have hpz : ∀ l, A.mul (p l) (Z.z l) = p l := fun l => by
    rw [← hpc l (Z.z l), ← hsum l, add_mul, hpp l, hpc l (A.γ *ᵥ p l), horth l, add_zero]
  have hzγ : ∀ l, A.mul (Z.z l) (A.γ *ᵥ p l) = A.γ *ᵥ p l := fun l => by
    rw [← hsum l, add_mul, horth l, γ_idem (hpp l), zero_add]
  have hzp : ∀ l, A.mul (Z.z l) (p l) = p l := fun l => by rw [hpc l (Z.z l), hpz l]
  have hoff : ∀ q : Fin Z.r → Fin A.N → ℂ, (∀ l, A.mul (Z.z l) (q l) = q l) →
      ∀ l l', l ≠ l' → A.mul (p l) (q l') = 0 := by
    intro q hq l l' h
    rw [← hpz l, ← hq l', mul_assoc', ← mul_assoc' (Z.z l), Z.orth, ite_eq_right h, zero_mul, mul_zero]
  have hdiag : ∀ q : Fin Z.r → Fin A.N → ℂ, (∀ l, A.mul (Z.z l) (q l) = q l) →
      A.mul (∑ l, p l) (∑ l, q l) = ∑ l, A.mul (p l) (q l) := by
    intro q hq
    rw [sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    exact Finset.sum_eq_single l (fun l' _ h => hoff q hq l l' (Ne.symm h)) (fun h => absurd (Finset.mem_univ l) h)
  have hγs : A.γ *ᵥ ∑ l, p l = ∑ l, A.γ *ᵥ p l := Matrix.mulVec_sum _ _ _
  refine _root_.SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra.trace_γ_eq_zero_of_queer (p := ∑ l, p l)
    (fun y => ?_) ?_ ?_ ?_
  · rw [mul_sum, sum_mul]
    exact Finset.sum_congr rfl fun l _ => hpc l y
  · rw [hdiag p hzp]
    exact Finset.sum_congr rfl fun l _ => hpp l
  · rw [hγs, hdiag _ hzγ]
    exact Finset.sum_eq_zero fun l _ => horth l
  · rw [hγs, ← Finset.sum_add_distrib, ← Z.sum]
    exact Finset.sum_congr rfl fun l _ => hsum l

/-- **The trace of the parity counts the even minus the odd coordinates**, so a parity of trace zero has as many even
as odd coordinates. -/
theorem card_eq_of_trace_γ_eq_zero {m m' : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin A.N)
    (hγ : ∀ x k, (A.γ *ᵥ x) (eqv k) = sgn (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) k) * x (eqv k))
    (htr : A.γ.trace = 0) : m = m' := by
  have hd : ∀ k, A.γ (eqv k) (eqv k) = sgn (Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) k) := fun k => by
    have h := hγ (Pi.single (eqv k) 1) k
    simpa [Matrix.mulVec_single_one] using h
  have ht : A.γ.trace = (m : ℂ) - m' := by
    rw [Matrix.trace, ← Equiv.sum_comp eqv]
    simp only [Matrix.diag_apply, hd, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgn_zero, sgn_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  rw [htr] at ht
  exact_mod_cast (sub_eq_zero.mp ht.symm)

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
