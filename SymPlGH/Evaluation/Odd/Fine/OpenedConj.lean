module

public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Chains.ShoreTransport

@[expose] public section

attribute [local simp] Function.swap

/-!
# The conjugate of an opened map through the unitary identifications of the duals (Section 15)

Lemma 13.19 (`F` is a strong monoidal dagger functor and keeps duals), Lemma 15.16 (`Wᵛ := F(Vᵛ)`, the genuine
dual), and its proof (the source identification `H : V_(R,-1) → V`
and its conjugate `conj H : V_(R,1) → Vᵛ`).

For two carriers `P`, `P'` with dual carriers `Q`, `Q'` (caps and cups natural for the codes, with the snakes), a
unitary natural map `f : P → P'` and a unitary natural map `f' : Q → Q'` with `cap' (f' ⊗ 1) = cap (1 ⊗ f^*)` (the
transpose of `f` for the two caps):

* `BimCat.polarHom_natural`: the unitary part of an isomorphism is natural for unitaries;
* `BimCat.pairing_ext`: a map into the dual of an exact pairing is determined by its evaluation;
* `rightDualIso_evaluation`: the canonical isomorphism of two duals carries one evaluation to the other;
* `dualCarrierHom_conj`: **the conjugate of the opening of `f`, read through the unitary identifications
  `F(P)ᵛ ≅ F(Q)`, `F(P')ᵛ ≅ F(Q')`, is the opening of `f'`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker MatrixOrder ComplexOrder

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The unitary part of an isomorphism is natural for unitaries**: if `e₁ C' = C e₂` with `C`, `C'` unitary,
then `u(e₁) C' = C u(e₂)`. -/
theorem polarHom_natural {X₁ Y₁ X₂ Y₂ : BimCat F} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂) (C : X₁ ⟶ X₂) (C' : Y₁ ⟶ Y₂)
    (hC : C ≫ adj C = 𝟙 X₁) (hC' : adj C ≫ C = 𝟙 X₂) (hD : C' ≫ adj C' = 𝟙 Y₁) (hD' : adj C' ≫ C' = 𝟙 Y₂)
    (h : e₁.hom ≫ C' = C ≫ e₂.hom) :
    polarHom e₁ ≫ C' = C ≫ polarHom e₂ := by
  have hc : (mat C)ᴴ * mat C = 1 := by
    have := congrArg mat hC; rwa [mat_comp, mat_adj, mat_id] at this
  have hc' : mat C * (mat C)ᴴ = 1 := by
    have := congrArg mat hC'; rwa [mat_comp, mat_adj, mat_id] at this
  have hd : (mat C')ᴴ * mat C' = 1 := by
    have := congrArg mat hD; rwa [mat_comp, mat_adj, mat_id] at this
  have hd' : mat C' * (mat C')ᴴ = 1 := by
    have := congrArg mat hD'; rwa [mat_comp, mat_adj, mat_id] at this
  have hm : mat C' * mat e₁.hom = mat e₂.hom * mat C := by
    have := congrArg mat h; rwa [mat_comp, mat_comp] at this
  -- `f₁ = C'^* f₂ C`
  have hf : mat e₁.hom = (mat C')ᴴ * mat e₂.hom * mat C := by
    rw [Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  -- the positive parts are conjugate
  have hG : mat (polarGram e₁) = (mat C)ᴴ * mat (polarGram e₂) * mat C := by
    simp only [mat_comp, mat_adj]
    rw [hf]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (mat C') ((mat C')ᴴ), hd', Matrix.one_mul]
  have hs₂ : 0 ≤ polarSqrt e₂ := CFC.sqrt_nonneg _
  have hsq : polarSqrt e₁ = (mat C)ᴴ * polarSqrt e₂ * mat C := by
    unfold polarSqrt
    rw [hG]
    refine CFC.sqrt_unique ?_ ?_
    · calc (mat C)ᴴ * CFC.sqrt (mat (polarGram e₂)) * mat C * ((mat C)ᴴ * CFC.sqrt (mat (polarGram e₂)) * mat C)
          = (mat C)ᴴ * CFC.sqrt (mat (polarGram e₂)) * (mat C * (mat C)ᴴ) * CFC.sqrt (mat (polarGram e₂)) *
              mat C := by simp only [Matrix.mul_assoc]
        _ = (mat C)ᴴ * mat (polarGram e₂) * mat C := by
            rw [hc', Matrix.mul_one, Matrix.mul_assoc ((mat C)ᴴ), polarSqrt_sq e₂]
    · exact Matrix.nonneg_iff_posSemidef.mpr
        ((Matrix.nonneg_iff_posSemidef.mp hs₂).conjTranspose_mul_mul_same (mat C))
  have hGi : mat (polarGramInv e₁) = (mat C)ᴴ * mat (polarGramInv e₂) * mat C := by
    have h1 := polarGramInv_mul e₁
    have h2 : mat (polarGram e₁) * ((mat C)ᴴ * mat (polarGramInv e₂) * mat C) = 1 := by
      rw [hG]
      calc (mat C)ᴴ * mat (polarGram e₂) * mat C * ((mat C)ᴴ * mat (polarGramInv e₂) * mat C)
          = (mat C)ᴴ * (mat (polarGram e₂) * (mat C * (mat C)ᴴ) * mat (polarGramInv e₂)) * mat C := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hc', Matrix.mul_one, polarGram_mul_inv, Matrix.mul_one, hc]
    calc mat (polarGramInv e₁) = mat (polarGramInv e₁) * (mat (polarGram e₁) *
          ((mat C)ᴴ * mat (polarGramInv e₂) * mat C)) := by rw [h2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hpsi : polarSqrtInv e₁ = (mat C)ᴴ * polarSqrtInv e₂ * mat C := by
    unfold polarSqrtInv
    rw [hsq, hGi]
    calc (mat C)ᴴ * polarSqrt e₂ * mat C * ((mat C)ᴴ * mat (polarGramInv e₂) * mat C)
        = (mat C)ᴴ * polarSqrt e₂ * (mat C * (mat C)ᴴ) * mat (polarGramInv e₂) * mat C := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  apply mat_injective
  rw [mat_comp, mat_comp, mat_polarHom, mat_polarHom, hpsi, hf]
  calc mat C' * ((mat C')ᴴ * mat e₂.hom * mat C * ((mat C)ᴴ * polarSqrtInv e₂ * mat C))
      = (mat C' * (mat C')ᴴ) * mat e₂.hom * (mat C * (mat C)ᴴ) * polarSqrtInv e₂ * mat C := by
        simp only [Matrix.mul_assoc]
    _ = mat e₂.hom * polarSqrtInv e₂ * mat C := by rw [hd', hc', Matrix.one_mul, Matrix.mul_one]

/-- **A map into the dual of an exact pairing is determined by its evaluation.** -/
theorem pairing_ext {X Y A : BimCat F} [ExactPairing X Y] {m m' : A ⟶ Y}
    (h : (m ▷ X) ≫ ε_ X Y = (m' ▷ X) ≫ ε_ X Y) : m = m' := by
  have key : ∀ t : A ⟶ Y, t = (ρ_ A).inv ≫ (A ◁ η_ X Y) ≫ (α_ A X Y).inv ≫ (((t ▷ X) ≫ ε_ X Y) ▷ Y) ≫
      (λ_ Y).hom := by
    intro t
    have hs := ExactPairing.coevaluation_evaluation X Y
    calc t = t ≫ (ρ_ Y).inv ≫ ((Y ◁ η_ X Y) ≫ (α_ Y X Y).inv ≫ (ε_ X Y ▷ Y)) ≫ (λ_ Y).hom := by
          rw [hs]; simp
      _ = _ := by
          rw [MonoidalCategory.comp_whiskerRight]
          simp only [Category.assoc]
          rw [← MonoidalCategory.associator_inv_naturality_left_assoc,
            MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  rw [key m, key m', h]

end Chains.BimCat

/-- **The canonical isomorphism of two duals carries the second evaluation to the first.** -/
theorem rightDualIso_evaluation {C : Type*} [Category C] [MonoidalCategory C] {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    ((rightDualIso p₁ p₂).hom ▷ X) ≫ @ExactPairing.evaluation C _ _ X Y₂ p₂ =
      @ExactPairing.evaluation C _ _ X Y₁ p₁ := by
  have h := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 X)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' Z Z' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Z] [DecidableEq Z]
  [Fintype Z'] [DecidableEq Z']
  (P : F.Carrier Y) (Q : F.Carrier Y') (P' : F.Carrier Z) (Q' : F.Carrier Z')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  {capM' : Matrix Unit (Z' × Z) ℂ} {cupM' : Matrix (Z × Z') Unit ℂ}
  (hcap' : CodeFamily.Carrier.Hom (Q'.tensor P') (CodeFamily.Carrier.unitC F) capM')
  (hcup' : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P'.tensor Q') cupM')
  (pP : CPass R V P) (pQ : CPass R V Q) (pU : CPass R V (CodeFamily.Carrier.unitC F))
  (pPQ : CPass R V (P.tensor Q)) (pQP : CPass R V (Q.tensor P))
  (pUP : CPass R V ((CodeFamily.Carrier.unitC F).tensor P)) (pPU : CPass R V (P.tensor (CodeFamily.Carrier.unitC F)))
  (pUQ : CPass R V ((CodeFamily.Carrier.unitC F).tensor Q)) (pQU : CPass R V (Q.tensor (CodeFamily.Carrier.unitC F)))
  (pPQ_P : CPass R V ((P.tensor Q).tensor P)) (pP_QP : CPass R V (P.tensor (Q.tensor P)))
  (pQP_Q : CPass R V ((Q.tensor P).tensor Q)) (pQ_PQ : CPass R V (Q.tensor (P.tensor Q)))
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (pP' : CPass R V P') (pQ' : CPass R V Q')
  (pPQ' : CPass R V (P'.tensor Q')) (pQP' : CPass R V (Q'.tensor P'))
  (pUP' : CPass R V ((CodeFamily.Carrier.unitC F).tensor P'))
  (pPU' : CPass R V (P'.tensor (CodeFamily.Carrier.unitC F)))
  (pUQ' : CPass R V ((CodeFamily.Carrier.unitC F).tensor Q'))
  (pQU' : CPass R V (Q'.tensor (CodeFamily.Carrier.unitC F)))
  (pPQ_P' : CPass R V ((P'.tensor Q').tensor P')) (pP_QP' : CPass R V (P'.tensor (Q'.tensor P')))
  (pQP_Q' : CPass R V ((Q'.tensor P').tensor Q')) (pQ_PQ' : CPass R V (Q'.tensor (P'.tensor Q')))
  (snakeL' : CodeFamily.Carrier.rightUnitorMat Z * ((1 : Matrix Z Z ℂ) ⊗ₖ capM') *
      (CodeFamily.Carrier.assocMat Z Z' Z)ᴴ * (cupM' ⊗ₖ (1 : Matrix Z Z ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Z)ᴴ = 1)
  (snakeR' : CodeFamily.Carrier.leftUnitorMat Z' * (capM' ⊗ₖ (1 : Matrix Z' Z' ℂ)) *
      CodeFamily.Carrier.assocMat Z' Z Z' * ((1 : Matrix Z' Z' ℂ) ⊗ₖ cupM') *
      (CodeFamily.Carrier.rightUnitorMat Z')ᴴ = 1)
  {f : Matrix Z Y ℂ} (hf : CodeFamily.Carrier.Hom P P' f) {f' : Matrix Z' Y' ℂ}
  (hf' : CodeFamily.Carrier.Hom Q Q' f') (pQP'' : CPass R V (Q.tensor P'))

include pQP'' in
/-- **The opened caps are carried by `f'` and `f^*`**: `(F(f') ⊗ 1) ev' = (1 ⊗ F(f)^*) ev` on `F(Q) ⊗ F(P')`,
from `cap' (f' ⊗ 1) = cap (1 ⊗ f^*)`. -/
theorem carrierEv_conj (hm : capM' * (f' ⊗ₖ (1 : Matrix Z Z ℂ)) = capM * ((1 : Matrix Y' Y' ℂ) ⊗ₖ fᴴ)) :
    (carrierHom R hV hp hf' pQ pQ' ▷ FO R hV hp P' pP') ≫ carrierEv R hV hp P' Q' hcap' pP' pQ' pU pQP' =
      (FO R hV hp Q pQ ◁ BimCat.adj (carrierHom R hV hp hf pP pP')) ≫ carrierEv R hV hp P Q hcap pP pQ pU pQP := by
  have ha : BimCat.adj (carrierHom R hV hp hf pP pP') = carrierHom R hV hp hf.adjoint pP' pP :=
    adj_carrierHom R hV hp hf pP pP'
  unfold carrierEv
  rw [ha, reassoc_of% (nat_left P' hf' pQ pQ' pP' pQP'' pQP'), reassoc_of% (nat_right Q hf.adjoint pQ pP' pP pQP'' pQP),
    carrierHom_comp_assoc, carrierHom_comp_assoc]
  congr 1
  congr 1
  apply carrierHom_congr
  exact hm

/-- The opening of a unitary natural map is unitary. -/
theorem carrierHom_unitary_iso (hfu : fᴴ * f = 1) :
    carrierHom R hV hp hf pP pP' ≫ BimCat.adj (carrierHom R hV hp hf pP pP') = 𝟙 _ := by
  rw [show BimCat.adj (carrierHom R hV hp hf pP pP') = carrierHom R hV hp hf.adjoint pP' pP from
    adj_carrierHom R hV hp hf pP pP', carrierHom_comp, carrierHom_congr R hV hp _ (CodeFamily.Carrier.Hom.id P) hfu,
    carrierHom_id]

/-- For a coisometric carrier matrix `f`, the adjoint of its carrier morphism followed by the
    morphism is the identity. -/
theorem carrierHom_unitary_coiso (hfc : f * fᴴ = 1) :
    BimCat.adj (carrierHom R hV hp hf pP pP') ≫ carrierHom R hV hp hf pP pP' = 𝟙 _ := by
  rw [show BimCat.adj (carrierHom R hV hp hf pP pP') = carrierHom R hV hp hf.adjoint pP' pP from
    adj_carrierHom R hV hp hf pP pP', carrierHom_comp, carrierHom_congr R hV hp _ (CodeFamily.Carrier.Hom.id P') hfc,
    carrierHom_id]

include pQP'' in
/-- **The conjugate of an opened unitary, read through the unitary identifications of the duals, is the opening of
its transpose** (Lemma 13.19; the proof of Lemma 15.16: the conjugate source
`conj H : V_(R,1) → Vᵛ`): for unitary natural maps
`f : P → P'`, `f' : Q → Q'` with `cap' (f' ⊗ 1) = cap (1 ⊗ f^*)`,
`u_P^* F(f)‾ u_(P') = F(f')`, `u_P : F(P)ᵛ ≅ F(Q)` the unitary identification of the duals. -/
theorem dualCarrierHom_conj (hfu : fᴴ * f = 1) (hfc : f * fᴴ = 1) (hf'u : f'ᴴ * f' = 1) (hf'c : f' * f'ᴴ = 1)
    (hm : capM' * (f' ⊗ₖ (1 : Matrix Z Z ℂ)) = capM * ((1 : Matrix Y' Y' ℂ) ⊗ₖ fᴴ)) :
    BimCat.adj (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) ≫ BimCat.conjHom (carrierHom R hV hp hf pP pP') ≫
      dualCarrierHom R hV hp P' Q' hcap' hcup' pP' pQ' pU pPQ' pQP' pUP' pPU' pUQ' pQU' pPQ_P' pP_QP' pQP_Q'
        pQ_PQ' snakeL' snakeR' = carrierHom R hV hp hf' pQ pQ' := by
  let gP := BimCat.dualPairing (FO R hV hp P pP)
  let cP := carrierPairing R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR
  let gP' := BimCat.dualPairing (FO R hV hp P' pP')
  let cP' := carrierPairing R hV hp P' Q' hcap' hcup' pP' pQ' pU pPQ' pQP' pUP' pPU' pUQ' pQU' pPQ_P' pP_QP'
    pQP_Q' pQ_PQ' snakeL' snakeR'
  have eT : ((rightDualIso gP cP).hom ▷ FO R hV hp P pP) ≫ carrierEv R hV hp P Q hcap pP pQ pU pQP =
      (FO R hV hp P pP).dualEv := rightDualIso_evaluation gP cP
  have eT' : ((rightDualIso gP' cP').hom ▷ FO R hV hp P' pP') ≫ carrierEv R hV hp P' Q' hcap' pP' pQ' pU pQP' =
      (FO R hV hp P' pP').dualEv := rightDualIso_evaluation gP' cP'
  have hT : (rightDualIso gP cP).hom ≫ carrierHom R hV hp hf' pQ pQ' =
      BimCat.conjHom (carrierHom R hV hp hf pP pP') ≫ (rightDualIso gP' cP').hom := by
    refine @BimCat.pairing_ext _ _ _ _ _ _ _ _ cP' _ _ ?_
    change (((rightDualIso gP cP).hom ≫ carrierHom R hV hp hf' pQ pQ') ▷ FO R hV hp P' pP') ≫
        carrierEv R hV hp P' Q' hcap' pP' pQ' pU pQP' =
      ((BimCat.conjHom (carrierHom R hV hp hf pP pP') ≫ (rightDualIso gP' cP').hom) ▷ FO R hV hp P' pP') ≫
        carrierEv R hV hp P' Q' hcap' pP' pQ' pU pQP'
    rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc,
      carrierEv_conj R hV hp P Q P' Q' hcap hcap' pP pQ pU pQP pP' pQ' pQP' hf hf' pQP'' hm, eT',
      ← MonoidalCategory.whisker_exchange_assoc, eT, BimCat.conjHom_dualEv]
  have hC := BimCat.conjHom_iso _ (carrierHom_unitary_iso R hV hp P P' pP pP' hf hfu)
  have hC' := BimCat.conjHom_coiso _ (carrierHom_unitary_coiso R hV hp P P' pP pP' hf hfc)
  have hD := carrierHom_unitary_iso R hV hp Q Q' pQ pQ' hf' hf'u
  have hD' := carrierHom_unitary_coiso R hV hp Q Q' pQ pQ' hf' hf'c
  have hpol := BimCat.polarHom_natural (rightDualIso gP cP) (rightDualIso gP' cP') _ _ hC hC' hD hD' hT
  have hco := dualCarrierHom_coiso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR
  unfold dualCarrierHom at hco ⊢
  rw [← hpol, ← Category.assoc, hco, Category.id_comp]

end Resolution

end SymPlGH.Evaluation.Odd
