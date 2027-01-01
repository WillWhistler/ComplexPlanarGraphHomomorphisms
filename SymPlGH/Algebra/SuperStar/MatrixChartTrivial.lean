module

public import SymPlGH.Algebra.SuperStar.MatrixChart

/-!
# A simple standard algebra with the trivial parity is a full matrix algebra

Section 15 (in matrix units the product of `B` is matrix multiplication divided by `m^(1/2)`, with the form
`m Tr` on each block; the form of `B` is the standard trace, `n Tr` on every ungraded simple block, in `omega` too).

For a finite `*`-superalgebra `A` with the trivial parity `γ = 1`, graded simplicity is simplicity, and the
queer type cannot occur: the standard basis is homogeneous of parity `0`, so a unitary carrying the
regular representation onto the queer model `M_k ⊗ Cl_1 ⊗ 1_m` would join every column `((a, t), b)` to a
basis vector of parity `0 = t + par_M(b)` for both values of `t`. In the matrix case the dimension of the
model `End(ℂ^P) ⊗ 1_m` is `|P|²`, so `dim A` is a square without assuming it, and the matrix case of
`exists_matrixChart` applies (`exists_matrixChart_of_trivialParity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar

open Matrix FinSuperStarAlgebra
open SymPlGH.Algebra.Super (GradedStarSub GradedSimple gradingOp graded_classification matrixModel
  queerModel sgn sgn_add sgn_zero)
open scoped Kronecker

/-- The grading operator of the zero parity is the identity. -/
theorem gradingOp_zero {n : Type} [Fintype n] [DecidableEq n] :
    gradingOp (fun _ : n => (0 : ZMod 2)) = 1 := by
  rw [gradingOp]
  simp only [sgn_zero]
  exact diagonal_one

variable {A : FinSuperStarAlgebra}

/-- **A simple standard finite `*`-algebra with the trivial parity is a full matrix algebra**
(Section 15): its dimension is a square `s²` and it has a unitary matrix chart onto
`End(ℂ^s)`. -/
theorem exists_matrixChart_of_trivialParity (hγ : A.γ = 1) (hA : A.GradedSimple) (hstd : A.Standard)
    (hN : 0 < A.N) :
    ∃ s : ℕ, 0 < s ∧ A.N = s ^ 2 ∧ ∃ par : Fin s → ZMod 2, Nonempty (MatrixChart A s par) := by
  have hG : A.γ = gradingOp (fun _ : Fin A.N => (0 : ZMod 2)) := by rw [hγ, gradingOp_zero]
  have h0 : EvenRep A (gradingOp (fun _ : Fin A.N => (0 : ZMod 2))) A.leftMat := by
    rw [← hG]
    exact evenRep_leftMat A
  have hrange : ∀ {n' : Type} [Fintype n'] (W : Matrix (Fin A.N) n' ℂ),
      Set.range (conjRep W A.leftMat) =
        (fun x => Wᴴ * x * W) '' ((imageSub _ h0).carrier : Set (Matrix (Fin A.N) (Fin A.N) ℂ)) := by
    intro n' _ W
    rw [imageSub_carrier, ← Set.range_comp]
    rfl
  rcases graded_classification _ (imageSub _ h0) (imageSub_gradedSimple hA _ h0) with
    ⟨p, q, m, parM, W, W1, W2, W3, W4⟩ | ⟨k, m, parM, W, W1, W2, W3, W4⟩
  · have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W _ _ W3)
    have hG' : gradingOp (fun j : (Fin p ⊕ Fin q) × Fin m =>
        Sum.elim (fun _ => (0 : ZMod 2)) (fun _ => 1) j.1 + parM j.2) =
        gradingOp (Sum.elim (fun _ : Fin p => (0 : ZMod 2)) (fun _ : Fin q => 1)) ⊗ₖ gradingOp parM := by
      rw [gradingOp, gradingOp, gradingOp, diagonal_kronecker_diagonal]
      congr 1
      funext j
      exact sgn_add _ _
    rw [hG'] at h1
    have hcard := card_eq_of_unitary W W1 W2
    have hm : 0 < m := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard; omega
      · exact h
    have hR : LinearMap.range (conjRep W A.leftMat) =
        LinearMap.range (krOne (Fin p ⊕ Fin q) m) := by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
      ext x
      simp [matrixModel, krOne_apply, eq_comm]
    have hdim := LinearMap.finrank_range_of_inj h1.inj
    rw [hR, LinearMap.finrank_range_of_inj (krOne_injective _ hm), Module.finrank_matrix,
      Module.finrank_fin_fun, Module.finrank_self, mul_one] at hdim
    have hNs : A.N = (Fintype.card (Fin p ⊕ Fin q)) ^ 2 := by rw [sq, hdim]
    have hs : 0 < Fintype.card (Fin p ⊕ Fin q) := by
      rcases Nat.eq_zero_or_pos (Fintype.card (Fin p ⊕ Fin q)) with h | h
      · rw [h] at hNs; omega
      · exact h
    exact ⟨_, hs, hNs, exists_matrixChart_of_model hstd hs hNs _ hm parM h1 hR⟩
  · exfalso
    have hcard := card_eq_of_unitary W W1 W2
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at hcard
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hcard; omega
      · exact h
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h] at hcard; omega
      · exact h
    have col : ∀ j : (Fin k × Fin 2) × Fin m, ∃ i, W i j ≠ 0 := by
      intro j
      by_contra hc
      push Not at hc
      have h := congrArg (fun X => X j j) W1
      simp [Matrix.mul_apply, conjTranspose_apply, hc] at h
    have par : ∀ j : (Fin k × Fin 2) × Fin m, ((j.1.2 : ℕ) : ZMod 2) + parM j.2 = 0 := by
      intro j
      obtain ⟨i, hi⟩ := col j
      exact (W3 i j hi).symm
    have e0 := par ((⟨0, hk⟩, 0), ⟨0, hm⟩)
    have e1 := par ((⟨0, hk⟩, 1), ⟨0, hm⟩)
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.val_one, Nat.cast_one] at e0 e1
    rw [e0, add_zero] at e1
    exact one_ne_zero e1

end SymPlGH.Algebra.SuperStar
