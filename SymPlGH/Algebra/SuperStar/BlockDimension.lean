module

public import SymPlGH.Algebra.SuperStar.MatrixChart

/-!
# The dimension of a graded-simple finite `*`-superalgebra (Lemmas 15.21 and 15.17)

Lemma 15.21 (graded-simple algebras of matrix or queer type, used as tensor factors), Section 15
(`d_B = dim B_i` counts vectors in the algebra).

A graded-simple finite `*`-superalgebra `A` with `dim A > 0` has dimension `s²` (matrix type `End(ℂ^{p|q})`,
`s = p + q`) or `2 k²` (queer type `M_k ⊗_gr Cl_1`), `s, k > 0` (`exists_sq_or_two_mul_sq`). The left regular
representation read in a homogeneous orthonormal basis is a graded-simple graded `*`-subalgebra of `End(ℂ^{dim A})`
(`imageSub`, `imageSub_gradedSimple`), unitarily the model `End(ℂ^{p|q}) ⊗ 1_m` or `(M_k ⊗ Cl_1) ⊗ 1_m` of the
graded classification (`graded_classification`); the representation is faithful, so `dim A` is the dimension
`(p + q)²` or `2 k²` of the model.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix
open SymPlGH.Algebra.Super (gradingOp graded_classification matrixModel queerModel)
open scoped Kronecker

variable {A : FinSuperStarAlgebra}

/-- **A graded-simple finite `*`-superalgebra has dimension `s²` or `2 k²`** (for Lemma 17.19): of
matrix type `End(ℂ^{p|q})` with `s = p + q`, or of queer type `M_k ⊗_gr Cl_1`; the dimension of the
image of the faithful left regular representation is that of the model of the graded classification. -/
theorem exists_sq_or_two_mul_sq (hA : A.GradedSimple) (hN : 0 < A.N) :
    (∃ s : ℕ, 0 < s ∧ A.N = s ^ 2) ∨ ∃ k : ℕ, 0 < k ∧ A.N = 2 * k ^ 2 := by
  obtain ⟨V, par0, Viso, Vco, Vγ⟩ := exists_homogeneousBasis A.γ A.γ_invol A.γ_herm
  have h0 : EvenRep A (gradingOp par0) (conjRep V A.leftMat) := (evenRep_leftMat A).conj V Viso Vco Vγ
  have hrange : ∀ {n' : Type} [Fintype n'] (W : Matrix (Fin A.N) n' ℂ),
      Set.range (conjRep W (conjRep V A.leftMat)) =
        (fun x => Wᴴ * x * W) '' ((imageSub par0 h0).carrier : Set (Matrix (Fin A.N) (Fin A.N) ℂ)) := by
    intro n' _ W
    rw [imageSub_carrier, ← Set.range_comp]
    rfl
  rcases graded_classification par0 (imageSub par0 h0) (imageSub_gradedSimple hA par0 h0) with
    ⟨p, q, m, parM, W, W1, W2, W3, W4⟩ | ⟨k, m, parM, W, W1, W2, W3, W4⟩
  · -- matrix type: the model `End(ℂ^{p|q}) ⊗ 1_m` has dimension `(p + q)²`
    left
    have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hcard := card_eq_of_unitary W W1 W2
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at hcard
        omega
      · exact h
    have hR : LinearMap.range (conjRep W (conjRep V A.leftMat)) =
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
      · rw [h] at hNs
        omega
      · exact h
    exact ⟨_, hs, hNs⟩
  · -- queer type: the model `(M_k ⊗ Cl_1) ⊗ 1_m` has dimension `2 k²`
    right
    have h1 := h0.conj W W1 W2 (gradingOp_mul_of_hom W par0 _ W3)
    have hcard := card_eq_of_unitary W W1 W2
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin] at hcard
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.mul_zero] at hcard
        omega
      · exact h
    have hR : LinearMap.range (conjRep W (conjRep V A.leftMat)) = LinearMap.range (queerMap k m) := by
      apply SetLike.coe_injective
      rw [LinearMap.coe_range, LinearMap.coe_range, hrange, W4]
      ext x
      simp [queerModel, queerMap, eq_comm]
    have hdim := LinearMap.finrank_range_of_inj h1.inj
    rw [hR, LinearMap.finrank_range_of_inj (queerMap_injective k hm), Module.finrank_prod,
      Module.finrank_matrix, Module.finrank_fin_fun, Module.finrank_self, Fintype.card_fin, mul_one] at hdim
    have hNk : A.N = 2 * k ^ 2 := by rw [← hdim]; ring
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hNk
        omega
      · exact h
    exact ⟨k, hk, hNk⟩

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
