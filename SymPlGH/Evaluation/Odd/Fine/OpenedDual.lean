module

public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Evaluation.Odd.Chains.BimPolar
public import SymPlGH.Evaluation.Odd.Chains.CutWire
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section

attribute [local simp] Function.swap

/-!
# The opening keeps duals (Lemmas 13.19 and 15.17)

Lemma 13.19 (`F` is a strong monoidal dagger functor and keeps duals),
Lemma 15.17 (`E_s = F(V_s) ⊗_K F(V_s)ᵛ`, composed by the opened cap),
Lemma 15.16 (`Wᵛ := F(Vᵛ)`, the genuine dual; `M = pW`, `Mᵛ`).

* `BimCat.dualPairing`: the genuine dual `(M, Mᵛ, ev, coev)` is an exact pairing.
* `carrierPairing`: at a passing component, a cap `Q ⊗ P → ℂ` and a cup `ℂ → P ⊗ Q` natural for
  the codes, with the two snake identities of matrices, open to an exact pairing of `F(P)` and
  `F(Q)`: `ev = Φ_(Q,P) F(cap) U⁻¹`, `coev = U F(cup) Φ_(P,Q)⁻¹`. The zigzags are the snakes of the
  carriers moved through the coherence of the opened tensor comparison.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The genuine dual is an exact pairing** (Lemma 13.19). -/
@[instance_reducible] def dualPairing (M : BimCat F) : ExactPairing M (dualObj M) where
  coevaluation' := M.dualCoev
  evaluation' := M.dualEv
  coevaluation_evaluation' := by
    have h := M.dual_snakeD
    calc (dualObj M ◁ M.dualCoev) ≫ (α_ (dualObj M) M (dualObj M)).inv ≫ (M.dualEv ▷ dualObj M)
        = (ρ_ (dualObj M)).hom ≫ ((ρ_ (dualObj M)).inv ≫ (dualObj M ◁ M.dualCoev) ≫
            (α_ (dualObj M) M (dualObj M)).inv ≫ (M.dualEv ▷ dualObj M) ≫ (λ_ (dualObj M)).hom) ≫
            (λ_ (dualObj M)).inv := by simp
      _ = _ := by rw [h, Category.id_comp]
  evaluation_coevaluation' := by
    have h := M.dual_snake
    calc (M.dualCoev ▷ M) ≫ (α_ M (dualObj M) M).hom ≫ (M ◁ M.dualEv)
        = (λ_ M).hom ≫ ((λ_ M).inv ≫ (M.dualCoev ▷ M) ≫ (α_ M (dualObj M) M).hom ≫
            (M ◁ M.dualEv) ≫ (ρ_ M).hom) ≫ (ρ_ M).inv := by simp
      _ = _ := by rw [h, Category.id_comp]

/-- **The conjugate of a map** `f̄ : Mᵛ → Nᵛ`, with matrix `(f*)ᵀ`. -/
def conjHom {M N : BimCat F} (f : M ⟶ N) : dualObj M ⟶ dualObj N :=
  ofMat (M := dualObj M) (N := dualObj N) ((mat (M := M) (N := N) f)ᴴ)ᵀ
    (fun a => by
      change ((mat f)ᴴ)ᵀ * (M.bim.right (MulOpposite.op a))ᵀ =
        (N.bim.right (MulOpposite.op a))ᵀ * ((mat f)ᴴ)ᵀ
      rw [← transpose_mul, ← transpose_mul]
      congr 1
      exact ((adj f).right_comm (MulOpposite.op a)).symm)
    (fun b => by
      change ((mat f)ᴴ)ᵀ * (M.bim.left (MulOpposite.unop b))ᵀ =
        (N.bim.left (MulOpposite.unop b))ᵀ * ((mat f)ᴴ)ᵀ
      rw [← transpose_mul, ← transpose_mul]
      congr 1
      exact ((adj f).left_comm (MulOpposite.unop b)).symm)

/-- The matrix of the conjugate of a bimodule map is the entrywise conjugate. -/
theorem mat_conjHom {M N : BimCat F} (f : M ⟶ N) : mat (conjHom f) = ((mat f)ᴴ)ᵀ := rfl

/-- **The conjugate of an isometry is an isometry.** -/
theorem conjHom_iso {M N : BimCat F} (f : M ⟶ N) (hf : f ≫ adj f = 𝟙 M) :
    conjHom f ≫ adj (conjHom f) = 𝟙 (dualObj M) := by
  have h : (mat f)ᴴ * mat f = 1 := by
    have := congrArg mat hf; rwa [mat_comp, mat_adj, mat_id] at this
  apply mat_injective
  rw [mat_comp, mat_adj, mat_conjHom, mat_id]
  have e : (((mat f)ᴴ)ᵀ)ᴴ = (mat f)ᵀ := by ext i j; simp
  change (((mat f)ᴴ)ᵀ)ᴴ * ((mat f)ᴴ)ᵀ = (1 : Matrix M.bim.ι M.bim.ι ℂ)
  rw [e, ← transpose_mul, h, transpose_one]

/-- **The range of the conjugate** is the transpose of the range. -/
theorem mat_conjHom_range {M N : BimCat F} (f : M ⟶ N) :
    mat (adj (conjHom f) ≫ conjHom f) = (mat (adj f ≫ f))ᵀ := by
  have e : (((mat f)ᴴ)ᵀ)ᴴ = (mat f)ᵀ := by ext i j; simp
  rw [mat_comp, mat_adj, mat_comp, mat_adj]
  change ((mat f)ᴴ)ᵀ * (((mat f)ᴴ)ᵀ)ᴴ = (mat f * (mat f)ᴴ)ᵀ
  rw [e, ← transpose_mul]

end Chains.BimCat

namespace Fine.OpenedCarrierData

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

/-- A composite of five openings whose matrices compose to the identity is the identity. -/
theorem openedHom_comp5_eq_id {D₀ D₁ D₂ D₃ D₄ : OpenedCarrierData laws std hV hp}
    {f₁ : Matrix D₁.Y D₀.Y ℂ} {f₂ : Matrix D₂.Y D₁.Y ℂ} {f₃ : Matrix D₃.Y D₂.Y ℂ}
    {f₄ : Matrix D₄.Y D₃.Y ℂ} {f₅ : Matrix D₀.Y D₄.Y ℂ}
    (h₁ : PassNatural D₀ D₁ f₁) (h₂ : PassNatural D₁ D₂ f₂) (h₃ : PassNatural D₂ D₃ f₃)
    (h₄ : PassNatural D₃ D₄ f₄) (h₅ : PassNatural D₄ D₀ f₅) (e : f₅ * f₄ * f₃ * f₂ * f₁ = 1) :
    openedHom f₁ h₁ ≫ openedHom f₂ h₂ ≫ openedHom f₃ h₃ ≫ openedHom f₄ h₄ ≫ openedHom f₅ h₅ =
      𝟙 D₀.letter := by
  rw [openedHom_comp h₄ h₅, openedHom_comp h₃, openedHom_comp h₂, openedHom_comp h₁]
  exact (openedHom_eq_of_eq _ _ (by simpa only [Matrix.mul_assoc] using e)).trans
    (openedHom_id _)

end Fine.OpenedCarrierData

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))

/-- The opened cup `𝟙 → F(P) ⊗ F(Q)`. -/
def carrierCoev : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶
    (carrierData R P hV hp pP).letter ⊗ (carrierData R Q hV hp pQ).letter :=
  (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫
    (carrierTensorIso R P Q hV hp pP pQ pPQ).inv

/-- The opened cap `F(Q) ⊗ F(P) → 𝟙`. -/
def carrierEv : (carrierData R Q hV hp pQ).letter ⊗ (carrierData R P hV hp pP).letter ⟶
    𝟙_ (BimCat (cornerRefFrobenius hV)) :=
  (carrierTensorIso R Q P hV hp pQ pP pQP).hom ≫ carrierHom R hV hp hcap pQP pU ≫
    (unitCarrierIso R hV hp pU).inv

variable
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))

include pUP pPU pPQ_P pP_QP in
/-- **The zigzag on `F(P)`**: `(coev ▷ F(P)) α (F(P) ◁ ev) = λ ρ⁻¹`, from the snake
`(1 ⊗ cap)(cup ⊗ 1) = 1` of the carriers. -/
theorem carrier_zigzag_left
    (snake : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1) :
    (carrierCoev R hV hp P Q hcup pP pQ pU pPQ ▷ (carrierData R P hV hp pP).letter) ≫
        (α_ _ _ _).hom ≫ ((carrierData R P hV hp pP).letter ◁ carrierEv R hV hp P Q hcap pP pQ pU pQP) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
  have hidP : carrierHom R hV hp (CodeFamily.Carrier.Hom.id P) pP pP = 𝟙 _ :=
    OpenedCarrierData.openedHom_id _
  -- the associativity square
  have hA := congrArg (fun t => ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ▷
      (carrierData R P hV hp pP).letter) ≫ t ≫ (carrierTensorIso R P (Q.tensor P) hV hp pP pQP pP_QP).inv)
    (carrierTensorIso_assoc R hV hp P Q P pP pQ pP pPQ pQP pPQ_P pP_QP)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, inv_hom_whiskerRight_assoc] at hA
  -- naturality for the cup and the cap
  have hB := carrierTensorIso_natural R hV hp hcup (CodeFamily.Carrier.Hom.id P) pU pP pUP pPQ pP pPQ_P
  rw [hidP, MonoidalCategory.tensorHom_id] at hB
  have hC := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id P) hcap pP pQP pP_QP pP pU pPU
  rw [hidP, MonoidalCategory.id_tensorHom] at hC
  have hC' : (carrierTensorIso R P (Q.tensor P) hV hp pP pQP pP_QP).inv ≫
      ((carrierData R P hV hp pP).letter ◁ carrierHom R hV hp hcap pQP pU) =
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron hcap) pP_QP pPU ≫
        (carrierTensorIso R P (CodeFamily.Carrier.unitC F) hV hp pP pU pPU).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hC, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- the unit squares
  have hD := carrierTensorIso_leftUnit' R hV hp P pU pP pUP
  have hD' : ((unitCarrierIso R hV hp pU).hom ▷ (carrierData R P hV hp pP).letter) ≫
      (carrierTensorIso R (CodeFamily.Carrier.unitC F) P hV hp pU pP pUP).hom =
      (λ_ _).hom ≫ carrierHom R hV hp (CodeFamily.Carrier.hom_unitor P).adjoint pP pUP := by
    rw [← hD]; simp
  have hE := carrierTensorIso_rightUnit R hV hp P pU pP pPU
  have hE' : (carrierTensorIso R P (CodeFamily.Carrier.unitC F) hV hp pP pU pPU).inv ≫
      ((carrierData R P hV hp pP).letter ◁ (unitCarrierIso R hV hp pU).inv) =
      carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor P) pPU pP ≫ (ρ_ _).inv := by
    have h1 : (carrierTensorIso R P (CodeFamily.Carrier.unitC F) hV hp pP pU pPU).inv ≫
        ((carrierData R P hV hp pP).letter ◁ (unitCarrierIso R hV hp pU).inv) =
        (carrierTensorIso R P (CodeFamily.Carrier.unitC F) hV hp pP pU pPU).inv ≫
        ((carrierData R P hV hp pP).letter ◁ (unitCarrierIso R hV hp pU).inv) ≫
        (ρ_ _).hom ≫ (ρ_ _).inv := by simp
    rw [h1, ← hE]
    simp
  -- the composite of the carrier maps is the snake
  have hF : carrierHom R hV hp (CodeFamily.Carrier.hom_unitor P).adjoint pP pUP ≫
      carrierHom R hV hp (hcup.kron (CodeFamily.Carrier.Hom.id P)) pUP pPQ_P ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q P).adjoint pPQ_P pP_QP ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron hcap) pP_QP pPU ≫
      carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor P) pPU pP = 𝟙 _ := by
    refine OpenedCarrierData.openedHom_comp5_eq_id _ _ _ _ _ ?_
    exact snake
  unfold carrierCoev carrierEv
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hA.symm, ← reassoc_of% hB, reassoc_of% hC', reassoc_of% hD', hE', reassoc_of% hF]

include pUQ pQU pQP_Q pQ_PQ in
/-- **The zigzag on `F(Q)`**: `(F(Q) ◁ coev) α⁻¹ (ev ▷ F(Q)) = ρ λ⁻¹`, from the snake
`(cap ⊗ 1)(1 ⊗ cup) = 1` of the carriers. -/
theorem carrier_zigzag_right
    (snake : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1) :
    ((carrierData R Q hV hp pQ).letter ◁ carrierCoev R hV hp P Q hcup pP pQ pU pPQ) ≫
        (α_ _ _ _).inv ≫ (carrierEv R hV hp P Q hcap pP pQ pU pQP ▷ (carrierData R Q hV hp pQ).letter) =
      (ρ_ _).hom ≫ (λ_ _).inv := by
  have hidQ : carrierHom R hV hp (CodeFamily.Carrier.Hom.id Q) pQ pQ = 𝟙 _ :=
    OpenedCarrierData.openedHom_id _
  have hA := congrArg (fun t => ((carrierData R Q hV hp pQ).letter ◁
      (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫ (α_ _ _ _).inv ≫ t ≫
      (carrierTensorIso R (Q.tensor P) Q hV hp pQP pQ pQP_Q).inv)
    (carrierTensorIso_assoc' R hV hp Q P Q pQ pP pQ pQP pPQ pQP_Q pQ_PQ)
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc] at hA
  have hB := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id Q) hcup pQ pU pQU pQ pPQ pQ_PQ
  rw [hidQ, MonoidalCategory.id_tensorHom] at hB
  have hC := carrierTensorIso_natural R hV hp hcap (CodeFamily.Carrier.Hom.id Q) pQP pQ pQP_Q pU pQ pUQ
  rw [hidQ, MonoidalCategory.tensorHom_id] at hC
  have hC' : (carrierTensorIso R (Q.tensor P) Q hV hp pQP pQ pQP_Q).inv ≫
      (carrierHom R hV hp hcap pQP pU ▷ (carrierData R Q hV hp pQ).letter) =
      carrierHom R hV hp (hcap.kron (CodeFamily.Carrier.Hom.id Q)) pQP_Q pUQ ≫
        (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hC, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hD := carrierTensorIso_rightUnit' R hV hp Q pU pQ pQU
  have hD' : ((carrierData R Q hV hp pQ).letter ◁ (unitCarrierIso R hV hp pU).hom) ≫
      (carrierTensorIso R Q (CodeFamily.Carrier.unitC F) hV hp pQ pU pQU).hom =
      (ρ_ _).hom ≫ carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor Q).adjoint pQ pQU := by
    rw [← hD]; simp
  have hE := carrierTensorIso_leftUnit R hV hp Q pU pQ pUQ
  have hE' : (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv ≫
      ((unitCarrierIso R hV hp pU).inv ▷ (carrierData R Q hV hp pQ).letter) =
      carrierHom R hV hp (CodeFamily.Carrier.hom_unitor Q) pUQ pQ ≫ (λ_ _).inv := by
    have h1 : (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv ≫
        ((unitCarrierIso R hV hp pU).inv ▷ (carrierData R Q hV hp pQ).letter) =
        (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv ≫
        ((unitCarrierIso R hV hp pU).inv ▷ (carrierData R Q hV hp pQ).letter) ≫
        (λ_ _).hom ≫ (λ_ _).inv := by simp
    rw [h1, ← hE]
    simp
  have hF : carrierHom R hV hp (CodeFamily.Carrier.hom_rightUnitor Q).adjoint pQ pQU ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id Q).kron hcup) pQU pQ_PQ ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc Q P Q) pQ_PQ pQP_Q ≫
      carrierHom R hV hp (hcap.kron (CodeFamily.Carrier.Hom.id Q)) pQP_Q pUQ ≫
      carrierHom R hV hp (CodeFamily.Carrier.hom_unitor Q) pUQ pQ = 𝟙 _ := by
    refine OpenedCarrierData.openedHom_comp5_eq_id _ _ _ _ _ ?_
    exact snake
  unfold carrierCoev carrierEv
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hA.symm, ← reassoc_of% hB, reassoc_of% hC', reassoc_of% hD', hE', reassoc_of% hF]

/-- **Lemma 13.19: the opening keeps duals**: the opened cap and cup are an exact pairing of `F(P)`
and `F(Q)`. -/
@[instance_reducible] def carrierPairing
    (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
    (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1) :
    ExactPairing (carrierData R P hV hp pP).letter (carrierData R Q hV hp pQ).letter where
  coevaluation' := carrierCoev R hV hp P Q hcup pP pQ pU pPQ
  evaluation' := carrierEv R hV hp P Q hcap pP pQ pU pQP
  coevaluation_evaluation' :=
    carrier_zigzag_right R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUQ pQU pQP_Q pQ_PQ snakeR
  evaluation_coevaluation' :=
    carrier_zigzag_left R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pPQ_P pP_QP snakeL

variable
    (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
    (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)

/-- **Lemma 15.16, Lemma 13.19: `F(P)ᵛ ≅ F(Q)` unitarily**: the unitary part of the canonical isomorphism
between the genuine dual and the opening of the dual carrier. -/
def dualCarrierHom : BimCat.dualObj (carrierData R P hV hp pP).letter ⟶ (carrierData R Q hV hp pQ).letter :=
  BimCat.polarHom (rightDualIso (BimCat.dualPairing _)
    (carrierPairing R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR))

/-- The comparison of the opened dual with the genuine dual is an isometry. -/
theorem dualCarrierHom_iso :
    dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR ≫ BimCat.adj (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU
          pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR) = 𝟙 _ :=
  BimCat.polarHom_iso _

/-- The comparison of the opened dual with the genuine dual is a coisometry. -/
theorem dualCarrierHom_coiso :
    BimCat.adj (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
        pQP_Q pQ_PQ snakeL snakeR) ≫ dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU
          pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR = 𝟙 _ :=
  BimCat.polarHom_coiso _

/-- The adjoint of a composite of bimodule maps is the reversed composite. -/
theorem adj_comp_bim {K' : Type} [Ring K'] [Algebra ℂ K'] [StarRing K'] {F' : RefFrobenius K'}
    {A B C : BimCat F'} (f : A ⟶ B) (g : B ⟶ C) :
    BimCat.adj (f ≫ g) = BimCat.adj g ≫ BimCat.adj f := by
  apply BimCat.mat_injective
  rw [BimCat.mat_adj, BimCat.mat_comp, BimCat.mat_comp, BimCat.mat_adj, BimCat.mat_adj,
    conjTranspose_mul]

variable (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

/-- **The dual of the cut wire inside the opened dual carrier** (Lemma 15.16): `Mᵛ = (pW)ᵛ`
for `M = pW`, `W = F(P)`, is an isometric image in `F(Q)` with range the right action of `p`. -/
def dualCut : BimCat.dualObj (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar) ⟶
    (carrierData R Q hV hp pQ).letter :=
  BimCat.conjHom (BimCat.cutι z hz _ hidem hstar) ≫
    dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR

/-- **The dual of the cut wire is an isometry.** -/
theorem dualCut_iso :
    dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR
        z hz hidem hstar ≫ BimCat.adj (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU
          pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR z hz hidem hstar) = 𝟙 _ := by
  unfold dualCut
  rw [adj_comp_bim, Category.assoc, reassoc_of% (dualCarrierHom_iso R hV hp P Q hcap hcup pP pQ pU
    pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR)]
  exact BimCat.conjHom_iso _ (BimCat.cutι_iso z hz _ hidem hstar)

/-- **The range of the dual of the cut wire is the right action of the position.** -/
theorem dualCut_range :
    BimCat.adj (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
        pQ_PQ snakeL snakeR z hz hidem hstar) ≫ dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP
          pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR z hz hidem hstar =
      unitRight (BimCat.centralUnit z hz) (carrierData R Q hV hp pQ).letter := by
  have hr : BimCat.adj (BimCat.conjHom (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) ≫
      BimCat.conjHom (BimCat.cutι z hz _ hidem hstar) =
      unitRight (BimCat.centralUnit z hz) (BimCat.dualObj (carrierData R P hV hp pP).letter) := by
    apply BimCat.mat_injective
    rw [BimCat.mat_conjHom_range, BimCat.cutι_range, BimCat.mat_unitLeft, BimCat.mat_unitRight]
    rfl
  unfold dualCut
  rw [adj_comp_bim, Category.assoc, reassoc_of% hr, unitRight_natural, ← Category.assoc,
    dualCarrierHom_coiso, Category.id_comp]

end Resolution

end SymPlGH.Evaluation.Odd
