module

public import SymPlGH.Evaluation.Odd.Fine.OpenedMiddleAction
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostCurry
public import SymPlGH.Evaluation.Odd.Fine.FineNatural

/-!
# An opened passage passes the middle action of a position at the cup (the proof of Lemma 15.16)

Lemma 15.16 and its proof: on a coefficient `b ⊗ x` the formula before the `z`
cut is the sum of `b γ_i(e_J) ⊗ C_J x` over slot colours; for either construction `S_0` preserves
each class and flips the unit, so it flips each class indicator; the fine object exchanges literally
with this opposite slot (Theorem 15.11), so in the first chart the multiplier is fixed by the
host, using the unit on the fine factor; and `c_p` fixes `u_s`.

For carriers `D`, `P`, `Q` opened at a component, a natural passage `ct` of `D` through `P ⊗ Q`, a
natural cup `η : 1 → P ⊗ Q`, and an element `T` central in the reference with `z = Vᴴ T V`:

* `whiskerLeft_middle`, `whiskerRight_middle`: the middle action `Φ⁻¹ (r(z) ▷ F(Q)) Φ` of `z` on
  `F(P ⊗ Q)`, whiskered by `F(D)` and read on `F(D ⊗ (P ⊗ Q))`, `F((P ⊗ Q) ⊗ D)`, is the middle
  action on `F((D ⊗ P) ⊗ Q)`, `F(P ⊗ (Q ⊗ D))` up to the opened associators;
* `unitSliceLeft_open`: `λ⁻¹ ((U F(η)) ▷ F(D)) Φ = F((η ⊗ 1) λ⁻¹)`;
* `tensorOpened_passes_middle`: if the right action of `z` reads `∑_j A_j ⊗ ρ_j` on `F(P)` and
  `∑_j A_j ⊗ (1 ⊗ ρ_j)` on `F(D ⊗ P)` (the reference passes `D` literally at the slots of `z`), and
  `ct` passes every `(ρ_j ⊗ 1) η` literally, then the opened passage `Φ F(ct) Φ⁻¹` passes the state
  `U F(η) Φ⁻¹ (r(z) ▷ F(Q)) Φ` literally.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Matrices

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
  [DecidableEq γ]

/-- Conjugating a left-bracketed triple Kronecker product by the associator matrix gives the
    right-bracketed product. -/
theorem assocMat_conj_kron (A : Matrix α α ℂ) (B : Matrix β β ℂ) (C : Matrix γ γ ℂ) :
    (CodeFamily.Carrier.assocMat α β γ)ᴴ * ((A ⊗ₖ B) ⊗ₖ C) * CodeFamily.Carrier.assocMat α β γ =
      A ⊗ₖ (B ⊗ₖ C) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [CodeFamily.Carrier.mul_assocMat_apply, FineCodeData.assocMat_adj_mul_apply']
  simp only [kroneckerMap_apply, mul_assoc]

/-- Conjugating a right-bracketed triple Kronecker product by the inverse associator matrix gives
    the left-bracketed product. -/
theorem assocMat_conj_kron' (A : Matrix α α ℂ) (B : Matrix β β ℂ) (C : Matrix γ γ ℂ) :
    CodeFamily.Carrier.assocMat α β γ * (A ⊗ₖ (B ⊗ₖ C)) * (CodeFamily.Carrier.assocMat α β γ)ᴴ =
      (A ⊗ₖ B) ⊗ₖ C := by
  rw [← assocMat_conj_kron A B C, ← Matrix.mul_assoc, ← Matrix.mul_assoc, assocMat_mul_conjTranspose,
    Matrix.one_mul, Matrix.mul_assoc, assocMat_mul_conjTranspose, Matrix.mul_one]

/-- Re-bracketing a sum of Kronecker products tensored with the identity gives the sum of the
    triple products with the identity on the last factor. -/
theorem kron_sum_one_submatrix {ι Z : Type} [Fintype ι] [Fintype Z] [DecidableEq Z]
    (A : ι → Matrix α α ℂ) (B : ι → Matrix β β ℂ) :
    ((∑ j, A j ⊗ₖ B j) ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix (Equiv.prodAssoc α β Z).symm
        (Equiv.prodAssoc α β Z).symm =
      ∑ j, A j ⊗ₖ (B j ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext ⟨a, b, z⟩ ⟨a', b', z'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply, Matrix.sum_apply]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The identity tensored with a sum `∑ⱼ Aⱼ ⊗ gⱼ`, sandwiched between `f` and `h`, distributes over
    the sum. -/
theorem one_kron_sum_mul {ι : Type} [Fintype ι] {r : ℕ} {X₁ X₂ X₃ X₄ : Type} [Fintype X₂] [Fintype X₃]
    (f : Matrix X₁ X₂ ℂ) (g : ι → Matrix X₂ X₃ ℂ) (h : Matrix X₃ X₄ ℂ)
    (A : ι → Matrix (Fin r) (Fin r) ℂ) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * (∑ j, A j ⊗ₖ g j) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h) =
      ∑ j, A j ⊗ₖ (f * g j * h) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- Version of `one_kron_sum_mul` with two matrices on the right. -/
theorem one_kron_sum_mul₄ {ι : Type} [Fintype ι] {r : ℕ} {X₁ X₂ X₃ X₄ X₅ : Type} [Fintype X₂]
    [Fintype X₃] [Fintype X₄] (f : Matrix X₁ X₂ ℂ) (g : ι → Matrix X₂ X₃ ℂ) (h₁ : Matrix X₃ X₄ ℂ)
    (h₂ : Matrix X₄ X₅ ℂ) (A : ι → Matrix (Fin r) (Fin r) ℂ) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) * (∑ j, A j ⊗ₖ g j) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h₁) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h₂) =
      ∑ j, A j ⊗ₖ (f * g j * h₁ * h₂) := by
  rw [Matrix.mul_assoc _ ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h₁), ← mul_kronecker_mul, Matrix.one_mul,
    one_kron_sum_mul]
  simp only [Matrix.mul_assoc]

/-- Version of `one_kron_sum_mul` with two matrices on each side. -/
theorem one_kron_sum_mul₅ {ι : Type} [Fintype ι] {r : ℕ} {X₁ X₂ X₃ X₄ X₅ X₆ : Type} [Fintype X₂]
    [Fintype X₃] [Fintype X₄] [Fintype X₅] (f₁ : Matrix X₁ X₂ ℂ) (f₂ : Matrix X₂ X₃ ℂ)
    (g : ι → Matrix X₃ X₄ ℂ) (h₁ : Matrix X₄ X₅ ℂ) (h₂ : Matrix X₅ X₆ ℂ)
    (A : ι → Matrix (Fin r) (Fin r) ℂ) :
    ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f₁) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f₂) * (∑ j, A j ⊗ₖ g j) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h₁) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ h₂) =
      ∑ j, A j ⊗ₖ (f₁ * f₂ * g j * h₁ * h₂) := by
  rw [← mul_kronecker_mul, Matrix.one_mul, one_kron_sum_mul₄]

/-- The identity of one reader at the cup: from `ct (1 ⊗ x) ρ⁻¹ = (x ⊗ 1) λ⁻¹` for
`x = (ρ ⊗ 1) η`, the two reassociated forms of the middle action at the cup agree. -/
theorem middle_slice_identity {Z₀ Y Y' : Type} [Fintype Z₀] [DecidableEq Z₀] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] (ct : Matrix ((Y × Y') × Z₀) (Z₀ × (Y × Y')) ℂ) (ρ : Matrix Y Y ℂ)
    (cupM : Matrix (Y × Y') Unit ℂ)
    (h : ct * (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ((ρ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM)) *
        (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ) =
      (((ρ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM) ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ) :
    ct * (CodeFamily.Carrier.assocMat Z₀ Y Y')ᴴ * (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        CodeFamily.Carrier.assocMat Z₀ Y Y' *
        (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ) =
      CodeFamily.Carrier.assocMat Y Y' Z₀ * (ρ ⊗ₖ (1 : Matrix (Y' × Z₀) (Y' × Z₀) ℂ)) *
        (CodeFamily.Carrier.assocMat Y Y' Z₀)ᴴ *
        ((cupM ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ) := by
  have e1 := assocMat_conj_kron (1 : Matrix Z₀ Z₀ ℂ) ρ (1 : Matrix Y' Y' ℂ)
  have e2 := assocMat_conj_kron' ρ (1 : Matrix Y' Y' ℂ) (1 : Matrix Z₀ Z₀ ℂ)
  rw [one_kronecker_one] at e2
  calc ct * (CodeFamily.Carrier.assocMat Z₀ Y Y')ᴴ * (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
        CodeFamily.Carrier.assocMat Z₀ Y Y' *
        (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ)
      = ct * ((CodeFamily.Carrier.assocMat Z₀ Y Y')ᴴ *
          (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ρ) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * CodeFamily.Carrier.assocMat Z₀ Y Y') *
          (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = ct * (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ((ρ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM)) *
          (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ) := by
        rw [e1, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ (ρ ⊗ₖ (1 : Matrix Y' Y' ℂ))),
          ← mul_kronecker_mul, Matrix.one_mul]
    _ = (((ρ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM) ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) *
          (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ := h
    _ = CodeFamily.Carrier.assocMat Y Y' Z₀ * (ρ ⊗ₖ (1 : Matrix (Y' × Z₀) (Y' × Z₀) ℂ)) *
          (CodeFamily.Carrier.assocMat Y Y' Z₀)ᴴ *
          ((cupM ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ) := by
        rw [e2, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

end Matrices

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Z₀ Y Y' : Type} [Fintype Z₀] [DecidableEq Z₀] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y']

/-- **The opened associator is unitary.** -/
theorem carrierHom_assoc_adj (D : F.Carrier Z₀) (P : F.Carrier Y) (Q : F.Carrier Y')
    (pD_PQ : CPass R V (D.tensor (P.tensor Q))) (pDP_Q : CPass R V ((D.tensor P).tensor Q)) :
    carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ = 𝟙 _ :=
  (OpenedCarrierData.openedHom_comp _ _).trans
    ((OpenedCarrierData.openedHom_eq_of_eq _ _ assocMat_conjTranspose_mul).trans
      (OpenedCarrierData.openedHom_id _))

/-- The carrier morphism of the adjoint carrier associator, followed by the carrier morphism of the
    associator, is the identity. -/
theorem carrierHom_adj_assoc (D : F.Carrier Z₀) (P : F.Carrier Y) (Q : F.Carrier Y')
    (pD_PQ : CPass R V (D.tensor (P.tensor Q))) (pDP_Q : CPass R V ((D.tensor P).tensor Q)) :
    carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q = 𝟙 _ :=
  (OpenedCarrierData.openedHom_comp _ _).trans
    ((OpenedCarrierData.openedHom_eq_of_eq _ _ assocMat_mul_conjTranspose).trans
      (OpenedCarrierData.openedHom_id _))

/-- **The middle action whiskered on the left** Lemma 15.16: read on `F(D ⊗ (P ⊗ Q))`, the
left whisker by `F(D)` of the middle action of `w` on `F(P ⊗ Q)` is the middle action of `w` on
`F((D ⊗ P) ⊗ Q)` between the opened associators. -/
theorem whiskerLeft_middle (D : F.Carrier Z₀) (P : F.Carrier Y) (Q : F.Carrier Y')
    (pD : CPass R V D) (pP : CPass R V P) (pQ : CPass R V Q) (pPQ : CPass R V (P.tensor Q))
    (pDP : CPass R V (D.tensor P)) (pD_PQ : CPass R V (D.tensor (P.tensor Q)))
    (pDP_Q : CPass R V ((D.tensor P).tensor Q)) (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _) :
    (FO R hV hp D pD ◁ ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
        (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) ≫
      (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom =
    (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫
      (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).inv ≫
      (unitRight w (FO R hV hp (D.tensor P) pDP) ▷ FO R hV hp Q pQ) ≫
      (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ := by
  have A' := carrierTensorIso_assoc' R hV hp D P Q pD pP pQ pDP pPQ pDP_Q pD_PQ
  have e := carrierHom_assoc_adj R hV hp D P Q pD_PQ pDP_Q
  have hΨ : (FO R hV hp D pD ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
      (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom =
      (α_ _ _ _).inv ≫ ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) ≫
        (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ := by
    rw [← reassoc_of% A']
    simp only [Iso.inv_hom_id_assoc]
    rw [e, Category.comp_id]
  have hr : (FO R hV hp D pD ◁ unitRight w (FO R hV hp P pP)) ≫
      (carrierTensorIso R D P hV hp pD pP pDP).hom =
      (carrierTensorIso R D P hV hp pD pP pDP).hom ≫ unitRight w (FO R hV hp (D.tensor P) pDP) := by
    rw [← MoritaWire.unitRight_tensor, unitRight_natural]
  have hA'' : (carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ =
      (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).hom ≫
        (FO R hV hp D pD ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ≫
        (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫
        (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).inv := by
    rw [reassoc_of% A', Iso.hom_inv_id, Category.comp_id]
  have hpre : (FO R hV hp D pD ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫
      (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
      ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) =
      (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫
        (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).inv := by
    rw [hA'']
    simp only [Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have h2 : (FO R hV hp D pD ◁ (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ)) ≫
      (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
      ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) =
      (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
        ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) ≫
        (unitRight w (FO R hV hp (D.tensor P) pDP) ▷ FO R hV hp Q pQ) := by
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc]
    simp only [← MonoidalCategory.comp_whiskerRight]
    rw [hr]
  calc (FO R hV hp D pD ◁ ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
          (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) ≫
        (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom
      = (FO R hV hp D pD ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫
          (FO R hV hp D pD ◁ (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ)) ≫
          (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
          ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) ≫
          (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).hom ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [hΨ]
    _ = (FO R hV hp D pD ◁ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫
          (α_ (FO R hV hp D pD) (FO R hV hp P pP) (FO R hV hp Q pQ)).inv ≫
          ((carrierTensorIso R D P hV hp pD pP pDP).hom ▷ FO R hV hp Q pQ) ≫
          (unitRight w (FO R hV hp (D.tensor P) pDP) ▷ FO R hV hp Q pQ) ≫
          (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).hom ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ := by
        rw [reassoc_of% h2]
    _ = _ := by
        rw [reassoc_of% hpre]

/-- **The middle action whiskered on the right** Lemma 15.16: read on `F((P ⊗ Q) ⊗ D)`, the
right whisker by `F(D)` of the middle action of `w` on `F(P ⊗ Q)` is the middle action of `w` on
`F(P ⊗ (Q ⊗ D))` between the opened associators. -/
theorem whiskerRight_middle (P : F.Carrier Y) (Q : F.Carrier Y') (D : F.Carrier Z₀)
    (pP : CPass R V P) (pQ : CPass R V Q) (pD : CPass R V D) (pPQ : CPass R V (P.tensor Q))
    (pQD : CPass R V (Q.tensor D)) (pPQ_D : CPass R V ((P.tensor Q).tensor D))
    (pP_QD : CPass R V (P.tensor (Q.tensor D))) (w : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ _) :
    (((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
        (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ▷
        FO R hV hp D pD) ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom =
    (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫
      (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).inv ≫
      (unitRight w (FO R hV hp P pP) ▷ FO R hV hp (Q.tensor D) pQD) ≫
      (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
  have A := carrierTensorIso_assoc R hV hp P Q D pP pQ pD pPQ pQD pPQ_D pP_QD
  have e := carrierHom_adj_assoc R hV hp P Q D pP_QD pPQ_D
  have hΨ : ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ▷ FO R hV hp D pD) ≫
      (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom =
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
        (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) ≫
        (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
    rw [← reassoc_of% A, e, Category.comp_id]
  have hA'' : (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
      (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) =
      ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ▷ FO R hV hp D pD) ≫
        (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫
        (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).inv := by
    rw [reassoc_of% A, Iso.hom_inv_id, Category.comp_id]
  have hpre : ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ▷ FO R hV hp D pD) ≫
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
      (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) =
      (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫
        (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).inv := by
    rw [hA'', ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp]
  have h2 : ((unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ▷ FO R hV hp D pD) ≫
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
      (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) =
      (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
        (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) ≫
        (unitRight w (FO R hV hp P pP) ▷ FO R hV hp (Q.tensor D) pQD) := by
    rw [MonoidalCategory.associator_naturality_left_assoc, ← MonoidalCategory.whisker_exchange]
  calc (((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
          (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) ▷
          FO R hV hp D pD) ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom
      = ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ▷ FO R hV hp D pD) ≫
          ((unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ▷ FO R hV hp D pD) ≫
          (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
          (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) ≫
          (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).hom ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [hΨ]
    _ = ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ▷ FO R hV hp D pD) ≫
          (α_ (FO R hV hp P pP) (FO R hV hp Q pQ) (FO R hV hp D pD)).hom ≫
          (FO R hV hp P pP ◁ (carrierTensorIso R Q D hV hp pQ pD pQD).hom) ≫
          (unitRight w (FO R hV hp P pP) ▷ FO R hV hp (Q.tensor D) pQD) ≫
          (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).hom ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
        rw [reassoc_of% h2]
    _ = _ := by
        rw [reassoc_of% hpre]

/-- The natural map `D → A ⊗ D`, `d ↦ η ⊗ d`. -/
theorem hom_unitSliceLeft {Ya : Type} [Fintype Ya] [DecidableEq Ya] (D : F.Carrier Z₀) (A : F.Carrier Ya)
    {v : Matrix Ya Unit ℂ} (hv : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A v) :
    CodeFamily.Carrier.Hom D (A.tensor D)
      ((v ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ) :=
  (CodeFamily.Carrier.hom_unitor D).adjoint.comp (hv.kron (CodeFamily.Carrier.Hom.id D))

/-- **The opened left unit slice**: `λ⁻¹ ((U F(η)) ▷ F(D)) Φ = F((η ⊗ 1) λ⁻¹)`. -/
theorem unitSliceLeft_open {Ya : Type} [Fintype Ya] [DecidableEq Ya] (D : F.Carrier Z₀)
    (A : F.Carrier Ya) {v : Matrix Ya Unit ℂ} (hv : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) A v)
    (pD : CPass R V D) (pA : CPass R V A) (pU : CPass R V (CodeFamily.Carrier.unitC F))
    (pAD : CPass R V (A.tensor D)) (pUD : CPass R V ((CodeFamily.Carrier.unitC F).tensor D)) :
    (λ_ (FO R hV hp D pD)).inv ≫
        (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pA) ▷ FO R hV hp D pD) ≫
        (carrierTensorIso R A D hV hp pA pD pAD).hom =
      carrierHom R hV hp (hom_unitSliceLeft D A hv) pD pAD := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, nat_left D hv pU pA pD pUD pAD,
    reassoc_of% (carrierTensorIso_leftUnit' R hV hp D pU pD pUD), carrierHom_comp]

/-- **An opened passage passes the middle action of a central element at the cup** (the proof of Lemma 15.16):
if the right action of `z = Vᴴ T V` reads `∑_j A_j ⊗ ρ_j` on `F(P)` and
`∑_j A_j ⊗ (1 ⊗ ρ_j)` on `F(D ⊗ P)`, and the natural passage `ct` of `D` through `P ⊗ Q` passes
every `(ρ_j ⊗ 1) η` literally, then `Φ F(ct) Φ⁻¹` passes `U F(η) Φ⁻¹ (r(z) ▷ F(Q)) Φ` literally. -/
theorem tensorOpened_passes_middle (D : F.Carrier Z₀) (P : F.Carrier Y) (Q : F.Carrier Y')
    {cupM : Matrix (Y × Y') Unit ℂ}
    (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
    {ct : Matrix ((Y × Y') × Z₀) (Z₀ × (Y × Y')) ℂ}
    (hct : CodeFamily.Carrier.Hom (D.tensor (P.tensor Q)) ((P.tensor Q).tensor D) ct)
    (pD : CPass R V D) (pP : CPass R V P) (pQ : CPass R V Q)
    (pU : CPass R V (CodeFamily.Carrier.unitC F)) (pPQ : CPass R V (P.tensor Q))
    (pDP : CPass R V (D.tensor P)) (pQD : CPass R V (Q.tensor D))
    (pD_PQ : CPass R V (D.tensor (P.tensor Q))) (pPQ_D : CPass R V ((P.tensor Q).tensor D))
    (pDP_Q : CPass R V ((D.tensor P).tensor Q)) (pP_QD : CPass R V (P.tensor (Q.tensor D)))
    (pDU : CPass R V (D.tensor (CodeFamily.Carrier.unitC F)))
    (pUD : CPass R V ((CodeFamily.Carrier.unitC F).tensor D))
    (T : R.refAlg) (central : ∀ T' ∈ R.refAlg, (T : Matrix (Fin k) (Fin k) ℂ) * T' = T' * T)
    (hz : ∀ a, (⟨cornerHom hV T, T, rfl⟩ : cornerAlg hV) * a = a * ⟨cornerHom hV T, T, rfl⟩)
    {ι : Type} [Fintype ι] (A : ι → Matrix (Fin r) (Fin r) ℂ) (ρ : ι → Matrix Y Y ℂ)
    (hP : (carrierData R P hV hp pP).rightW (T : Matrix (Fin k) (Fin k) ℂ) = ∑ j, A j ⊗ₖ ρ j)
    (hDP : (carrierData R (D.tensor P) hV hp pDP).rightW (T : Matrix (Fin k) (Fin k) ℂ) =
      ∑ j, A j ⊗ₖ ((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ρ j))
    (hkeep : ∀ j, ct * (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ((ρ j ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM)) *
        (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ) =
      (((ρ j ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM) ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) *
        (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ) :
    (ρ_ (FO R hV hp D pD)).inv ≫ (FO R hV hp D pD ◁
        (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ) ≫
          ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
            (unitRight (BimCat.centralUnit _ hz) (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫
            (carrierTensorIso R P Q hV hp pP pQ pPQ).hom))) ≫
      tensorOpened R hV hp hct pD pPQ pD_PQ pPQ pD pPQ_D =
    (λ_ (FO R hV hp D pD)).inv ≫
      ((((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ) ≫
          ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
            (unitRight (BimCat.centralUnit _ hz) (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫
            (carrierTensorIso R P Q hV hp pP pQ pPQ).hom)) ▷ FO R hV hp D pD) := by
  set w := BimCat.centralUnit (F := cornerRefFrobenius hV) _ hz with hw
  set S := (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ with hS
  set mid := (carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
    (unitRight w (FO R hV hp P pP) ▷ FO R hV hp Q pQ) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom
    with hmid
  set midDP := (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).inv ≫
    (unitRight w (FO R hV hp (D.tensor P) pDP) ▷ FO R hV hp Q pQ) ≫
    (carrierTensorIso R (D.tensor P) Q hV hp pDP pQ pDP_Q).hom with hmidDP
  set midPQD := (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).inv ≫
    (unitRight w (FO R hV hp P pP) ▷ FO R hV hp (Q.tensor D) pQD) ≫
    (carrierTensorIso R P (Q.tensor D) hV hp pP pQD pP_QD).hom with hmidPQD
  have key1 : (FO R hV hp D pD ◁ (S ≫ mid)) ≫ (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom =
      (FO R hV hp D pD ◁ S) ≫ (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫ midDP ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      whiskerLeft_middle R hV hp D P Q pD pP pQ pPQ pDP pD_PQ pDP_Q w, hmidDP]
    simp only [Category.assoc]
  have key2 : ((S ≫ mid) ▷ FO R hV hp D pD) ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom =
      (S ▷ FO R hV hp D pD) ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫ midPQD ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
      whiskerRight_middle R hV hp P Q D pP pQ pD pPQ pQD pPQ_D pP_QD w, hmidPQD]
    simp only [Category.assoc]
  have key3 : (ρ_ (FO R hV hp D pD)).inv ≫ (FO R hV hp D pD ◁ S) ≫
      (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom =
      carrierHom R hV hp (hom_unitSlice D (P.tensor Q) hcup) pD pD_PQ :=
    unitSlice_open R hV hp pU D (P.tensor Q) hcup pD pPQ pD_PQ pDU
  have key4 : (λ_ (FO R hV hp D pD)).inv ≫ (S ▷ FO R hV hp D pD) ≫
      (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom =
      carrierHom R hV hp (hom_unitSliceLeft D (P.tensor Q) hcup) pD pPQ_D :=
    unitSliceLeft_open R hV hp D (P.tensor Q) hcup pD pPQ pU pPQ_D pUD
  have key5 : carrierHom R hV hp (hom_unitSlice D (P.tensor Q) hcup) pD pD_PQ ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫ midDP ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ ≫
      carrierHom R hV hp hct pD_PQ pPQ_D =
      carrierHom R hV hp (hom_unitSliceLeft D (P.tensor Q) hcup) pD pPQ_D ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫ midPQD ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D := by
    have hmL : BimCat.mat midDP =
        ((carrierData R (D.tensor P) hV hp pDP).rightW (T : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (1 : Matrix Y' Y' ℂ)).submatrix (Equiv.prodAssoc (Fin r) (Z₀ × Y) Y').symm
          (Equiv.prodAssoc (Fin r) (Z₀ × Y) Y').symm := by
      have h := carrierTensorIso_middle R (D.tensor P) Q hV hp pDP pQ pDP_Q T central hz
      rw [OpenedCarrierData.mat_unitRight_letter] at h
      exact h
    have hmR : BimCat.mat midPQD =
        ((carrierData R P hV hp pP).rightW (T : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ
          (1 : Matrix (Y' × Z₀) (Y' × Z₀) ℂ)).submatrix (Equiv.prodAssoc (Fin r) Y (Y' × Z₀)).symm
          (Equiv.prodAssoc (Fin r) Y (Y' × Z₀)).symm := by
      have h := carrierTensorIso_middle R P (Q.tensor D) hV hp pP pQD pP_QD T central hz
      rw [OpenedCarrierData.mat_unitRight_letter] at h
      exact h
    have hmat : ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ ct) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Z₀ Y Y')ᴴ) *
        ((∑ j, A j ⊗ₖ ((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ ρ j)) ⊗ₖ (1 : Matrix Y' Y' ℂ)).submatrix
          (Equiv.prodAssoc (Fin r) (Z₀ × Y) Y').symm (Equiv.prodAssoc (Fin r) (Z₀ × Y) Y').symm *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Z₀ Y Y') *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ
          (((1 : Matrix Z₀ Z₀ ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z₀)ᴴ)) =
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Y Y' Z₀) *
        ((∑ j, A j ⊗ₖ ρ j) ⊗ₖ (1 : Matrix (Y' × Z₀) (Y' × Z₀) ℂ)).submatrix
          (Equiv.prodAssoc (Fin r) Y (Y' × Z₀)).symm (Equiv.prodAssoc (Fin r) Y (Y' × Z₀)).symm *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat Y Y' Z₀)ᴴ) *
        ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ
          ((cupM ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) * (CodeFamily.Carrier.leftUnitorMat Z₀)ᴴ)) := by
      rw [kron_sum_one_submatrix, kron_sum_one_submatrix, one_kron_sum_mul₅, one_kron_sum_mul₄]
      refine Finset.sum_congr rfl fun j _ => ?_
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact middle_slice_identity ct (ρ j) cupM (hkeep j)
    apply BimCat.mat_injective
    simp only [BimCat.mat_comp, mat_carrierHom]
    rw [hmL, hmR, hDP, hP]
    exact hmat
  unfold tensorOpened
  calc (ρ_ (FO R hV hp D pD)).inv ≫ (FO R hV hp D pD ◁ (S ≫ mid)) ≫
        (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
        carrierHom R hV hp hct pD_PQ pPQ_D ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).inv
      = ((ρ_ (FO R hV hp D pD)).inv ≫ (FO R hV hp D pD ◁ S) ≫
          (carrierTensorIso R D (P.tensor Q) hV hp pD pPQ pD_PQ).hom) ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q) pD_PQ pDP_Q ≫ midDP ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc D P Q).adjoint pDP_Q pD_PQ ≫
          carrierHom R hV hp hct pD_PQ pPQ_D ≫ (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).inv := by
        rw [reassoc_of% key1]
        simp only [Category.assoc]
    _ = ((λ_ (FO R hV hp D pD)).inv ≫ (S ▷ FO R hV hp D pD) ≫
          (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).hom) ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D).adjoint pPQ_D pP_QD ≫ midPQD ≫
          carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q D) pP_QD pPQ_D ≫
          (carrierTensorIso R (P.tensor Q) D hV hp pPQ pD pPQ_D).inv := by
        rw [key3, key4, reassoc_of% key5]
    _ = _ := by
        simp only [Category.assoc]
        rw [← reassoc_of% key2, Iso.hom_inv_id, Category.comp_id]

end Resolution

end SymPlGH.Evaluation.Odd.Fine
