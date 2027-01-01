module

public import SymPlGH.Paper.Section15PiecesChartDomain1572

/-!
# An algebra identified with the graded product of two graded-simple algebras is graded-simple (Lemma 15.72, Step 8)

Let `Sg` be a finite `*`-superalgebra and `W` a linear isomorphism of its coordinates with those of `B ⊗ B'`, carrying
the product of `Sg` to the product of the graded product of `B` with the super-opposite of `B'`
(`W (a b) = (W a) · (W b)`, `gMulL`) and the parity of `Sg` to `γ ⊗ γ'`. When `B` and `B'` are graded-simple, so is
`Sg`, and its dimension is the product of theirs.

* `gRight_mulVec_eq_gMulL`: the right multiplication by `x ⊗ y` of an element `w` is `w · (x ⊗ y)`;
* `gradedSimple_of_gradedTensorEquiv`: **the graded-simplicity of `Sg`**: a graded ideal of `Sg` is carried by `W` to a
  graded ideal of the product (`IsGradedTensorIdeal`), which is `⊥` or `⊤` (`gradedTensor_gradedSimple`);
* `N_of_gradedTensorEquiv`: `Sg.N = B.N · B'.N`;
* `gradedSimple_sq_of_gradedTensorEquiv`: for two summands of one dimension `d`, `Sg` is graded-simple of dimension
  `d²`.

Paper: Lemma 15.72 (Step 8, the product of the two actions: `𝖠` is the product of the two summands, the first with the
opposite product, a graded tensor product of graded-simple algebras; Step 9 and Lemma 15.72(ii), `End(ℂ^{p|q})` with
`p + q = d`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Algebra.SuperStar SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
open scoped BigOperators Kronecker

variable {B B' : FinSuperStarAlgebra}

/-- **The right multiplication by `x ⊗ y` of `w` is the product `w · (x ⊗ y)`.** -/
theorem gRight_mulVec_eq_gMulL (x : Fin B.N → ℂ) (y : Fin B'.N → ℂ) (w : Fin B.N × Fin B'.N → ℂ) :
    gRight B B' x y *ᵥ w = gMulL B B' w *ᵥ vecTensor x y := by
  conv_lhs => rw [vec_eq_sum_vecTensor w]
  simp only [gMulL, mulVec_sum, sum_mulVec, mulVec_smul, smul_mulVec, gRight_mulVec_vecTensor,
    gLeft_mulVec_vecTensor]

variable {Sg : FinSuperStarAlgebra} (W : (Fin Sg.N → ℂ) ≃ₗ[ℂ] (Fin B.N × Fin B'.N → ℂ))
  (hmul : ∀ a b, W (Sg.mul a b) = gMulL B B' (W a) *ᵥ W b) (hγ : ∀ a, W (Sg.γ *ᵥ a) = gParity B B' *ᵥ W a)

include hmul hγ in
/-- **An algebra identified with the graded product of two graded-simple algebras is graded-simple** (Lemma 15.72,
Step 8): a graded two-sided ideal of `Sg` is carried by `W` to a graded two-sided ideal of the graded product of `B`
with the super-opposite of `B'`, which is `⊥` or `⊤`. -/
theorem gradedSimple_of_gradedTensorEquiv (hB : B.GradedSimple) (hB' : B'.GradedSimple) : Sg.GradedSimple := by
  intro I hl hr hI
  let J : Submodule ℂ (Fin B.N × Fin B'.N → ℂ) := I.map W.toLinearMap
  have memJ : ∀ w, w ∈ J ↔ W.symm w ∈ I := fun w => by
    change w ∈ Submodule.map W.toLinearMap I ↔ _
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨W.symm w, h, by simp⟩
  have hJ : IsGradedTensorIdeal J := by
    refine ⟨fun x y w hw => ?_, fun x y w hw => ?_, fun w hw => ?_⟩
    · rw [memJ] at hw ⊢
      have e : gLeft B B' x y *ᵥ w = W (Sg.mul (W.symm (vecTensor x y)) (W.symm w)) := by
        rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, gMulL_vecTensor]
      rw [e, LinearEquiv.symm_apply_apply]
      exact hl _ hw _
    · rw [memJ] at hw ⊢
      have e : gRight B B' x y *ᵥ w = W (Sg.mul (W.symm w) (W.symm (vecTensor x y))) := by
        rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, gRight_mulVec_eq_gMulL]
      rw [e, LinearEquiv.symm_apply_apply]
      exact hr _ hw _
    · rw [memJ] at hw ⊢
      have e : gParity B B' *ᵥ w = W (Sg.γ *ᵥ W.symm w) := by rw [hγ, LinearEquiv.apply_symm_apply]
      rw [e, LinearEquiv.symm_apply_apply]
      exact hI _ hw
  rcases gradedTensor_gradedSimple hB hB' J hJ with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    have : W x ∈ J := (memJ _).mpr (by simpa using hx)
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]
    simpa using this
  · right
    rw [eq_top_iff]
    intro x _
    have : W x ∈ J := by rw [h]; exact Submodule.mem_top
    simpa using (memJ _).mp this

omit hmul hγ in
include W in
/-- The dimension of an algebra identified with the product: `Sg.N = B.N · B'.N`. -/
theorem N_of_gradedTensorEquiv : Sg.N = B.N * B'.N := by
  have h := LinearEquiv.finrank_eq W
  simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] using h

include hmul hγ in
/-- **The product of two graded-simple summands of one dimension `d` is graded-simple of dimension `d²`**
(Lemma 15.72, Step 8, Step 9). -/
theorem gradedSimple_sq_of_gradedTensorEquiv (hB : B.GradedSimple) (hB' : B'.GradedSimple) {d : ℕ} (hBd : B.N = d)
    (hB'd : B'.N = d) : Sg.GradedSimple ∧ Sg.N = d ^ 2 :=
  ⟨gradedSimple_of_gradedTensorEquiv W hmul hγ hB hB', by rw [N_of_gradedTensorEquiv W, hBd, hB'd, sq]⟩

end SymPlGH.Paper.Section15Steps
