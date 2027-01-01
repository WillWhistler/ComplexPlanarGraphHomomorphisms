module

public import SymPlGH.Evaluation.Odd.Fine.ShoreHostOpen
public import SymPlGH.Evaluation.Odd.Fine.OpenedComposition
public import SymPlGH.Evaluation.Odd.Fine.HostOpened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host map is multiplicative (Section 15)

Section 15 (`F(Z_R)` is the sum over the right positions `j` of the `E_(z^R_j)`;
`E_p = M Mᵛ` with `d = c⁻¹ ev_M`), Lemma 13.19.

For the host map `s = τ F(G)*`, `τ = (ι ⊗ jd) Φ`, of the cut wire `M = pW`:

* `hostTau_comp_adj`: when the corner of `F(V ⊗ Vᵛ)` lies in the range of the chart, `τ F(G)* F(G) = τ`;
* `tensor_endMul`: the composition through a contraction `e` restricts, along `ι ⊗ j`, to the
  composition through `(j ⊗ ι) e`;
* `hostTau_mul`: the opened composition of `End V` restricts along `τ` to the composition of
  `M Mᵛ` through `ev_M`;
* `hostMap_mul`: if the chart is multiplicative up to `c⁻¹` (`g μ = c⁻¹ · comp (g ⊗ g)`), the host
  map carries the product of `E_p = M Mᵛ` (with `d = c⁻¹ ev_M`) to the product of the host.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

/-- **The composition through a contraction restricts along `ι ⊗ j`**: for `e : Wᵛ ⊗ W → 1`, the
composition `(1 ⊗ e ⊗ 1)` of `W ⊗ Wᵛ` after `(ι ⊗ j) ⊗ (ι ⊗ j)` is the composition of `M ⊗ Mᵛ`
through `(j ⊗ ι) e`, followed by `ι ⊗ j`. -/
theorem tensor_endMul {C : Type*} [Category C] [MonoidalCategory C] {M Md W Wv : C} (ι : M ⟶ W)
    (j : Md ⟶ Wv) (e : Wv ⊗ W ⟶ 𝟙_ C) :
    ((ι ⊗ₘ j) ⊗ₘ (ι ⊗ₘ j)) ≫ (α_ W Wv (W ⊗ Wv)).hom ≫ (W ◁ (α_ Wv W Wv).inv) ≫
        (W ◁ (e ▷ Wv)) ≫ (W ◁ (λ_ Wv).hom) =
      (α_ M Md (M ⊗ Md)).hom ≫ (M ◁ (α_ Md M Md).inv) ≫ (M ◁ (((j ⊗ₘ ι) ≫ e) ▷ Md)) ≫
        (M ◁ (λ_ Md).hom) ≫ (ι ⊗ₘ j) := by
  have inner : (j ⊗ₘ (ι ⊗ₘ j)) ≫ (α_ Wv W Wv).inv ≫ (e ▷ Wv) ≫ (λ_ Wv).hom =
      (α_ Md M Md).inv ≫ (((j ⊗ₘ ι) ≫ e) ▷ Md) ≫ (λ_ Md).hom ≫ j := by
    rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  rw [associator_naturality_assoc, MonoidalCategory.tensorHom_def ι, Category.assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp, inner, ← whisker_exchange]
  simp only [whiskerLeft_comp, Category.assoc, MonoidalCategory.tensorHom_def']

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {M Md W Wv E Z : BimCat F} {ι : M ⟶ W} {j : Md ⟶ Wv} {Φ : W ⊗ Wv ≅ E} {G : Z ⟶ E}
  {p : 𝟙_ (BimCat F) ⟶ 𝟙_ (BimCat F)}

/-- **`τ` lies in the range of the chart**: `τ G* G = τ` when the corner `p E p` does. -/
theorem hostTau_comp_adj (hι : ι ≫ adj ι = 𝟙 M) (hj : j ≫ adj j = 𝟙 Md)
    (hιr : adj ι ≫ ι = unitLeft p W) (hjr : adj j ≫ j = unitRight p Wv) (hΦ : adj Φ.hom = Φ.inv)
    (hZ : unitLeft p E ≫ unitRight p E ≫ adj G ≫ G = unitLeft p E ≫ unitRight p E) :
    hostTau ι j Φ ≫ adj G ≫ G = hostTau ι j Φ := by
  have e : hostTau ι j Φ = hostTau ι j Φ ≫ unitLeft p E ≫ unitRight p E := by
    rw [← hostTau_range hιr hjr hΦ, ← Category.assoc, hostTau_iso hι hj hΦ, Category.id_comp]
  rw [e]
  simp only [Category.assoc]
  rw [hZ]

end Chains.BimCat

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
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card Y : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card Y : ℂ) • 1)
  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)
  (pE2 : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (pP_QE : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor (P.tensor Q))) sort R.ι) (V * Vᴴ))
  (pP_QPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor ((Q.tensor P).tensor Q)) sort R.ι) (V * Vᴴ))
  (pP_UQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor ((CodeFamily.Carrier.unitC F).tensor Q)) sort R.ι) (V * Vᴴ))

/-- `τ = (ι ⊗ jd) Φ : M ⊗ Mᵛ → F(V ⊗ Vᵛ)` of the cut wire. -/
abbrev cutTau :
    BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar ⊗
      BimCat.dualObj (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar) ⟶
      (carrierData R (P.tensor Q) hV hp pPQ).letter :=
  BimCat.hostTau (BimCat.cutι z hz _ hidem hstar)
    (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR
      z hz hidem hstar)
    (carrierTensorIso R P Q hV hp pP pQ pPQ)

include hcapG hcupG in
/-- **The cut evaluation through the opened cap** (Section 15): `(jd ⊗ ι) F(cap) = ev_M`. -/
theorem dualCut_carrierEv :
    (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z hz hidem hstar ⊗ₘ BimCat.cutι z hz _ hidem hstar) ≫
      carrierEv R hV hp P Q hcap pP pQ pU pQP =
      (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualEv := by
  unfold dualCut
  rw [MonoidalCategory.tensorHom_def', MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [dualCarrierHom_ev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
      pQ_PQ snakeL snakeR hcapG hcupG, ← Category.assoc, ← MonoidalCategory.tensorHom_def',
    Chains.BimCat.dualEv_conj _ (BimCat.cutι_iso z hz _ hidem hstar)]

include hcapG hcupG in
/-- **The opened composition of `End V` restricts along `τ` to the composition of `M Mᵛ`**
(Lemma 13.19 and Section 15). -/
theorem cutTau_mul :
    (cutTau R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z hz hidem hstar ⊗ₘ
      cutTau R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z hz hidem hstar) ≫
      (carrierTensorIso R (P.tensor Q) (P.tensor Q) hV hp pPQ pPQ pE2).hom ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q (P.tensor Q)).adjoint pE2 pP_QE ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc Q P Q))
        pP_QE pP_QPQ ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (hcap.kron (CodeFamily.Carrier.Hom.id Q)))
        pP_QPQ pP_UQ ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.hom_unitor Q))
        pP_UQ pPQ =
    (α_ _ _ _).hom ≫ (_ ◁ (α_ _ _ _).inv) ≫
      (_ ◁ ((BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualEv ▷ _)) ≫
      (_ ◁ (λ_ _).hom) ≫
      cutTau R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z hz hidem hstar := by
  dsimp only [cutTau, BimCat.hostTau]
  rw [← tensorHom_comp_tensorHom, Category.assoc,
    openedComposition_eq R hV hp P Q hcap pP pQ pU pPQ pQP pE2 pP_QE pP_QPQ pP_UQ pQ_PQ pQP_Q pUQ,
    ← dualCut_carrierEv R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
      pQ_PQ snakeL snakeR hcapG hcupG z hz hidem hstar]
  have hT := tensor_endMul (BimCat.cutι z hz _ hidem hstar)
    (dualCut R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR z hz hidem hstar) (carrierEv R hV hp P Q hcap pP pQ pU pQP)
  exact (reassoc_of% hT) (carrierTensorIso R P Q hV hp pP pQ pPQ).hom

variable {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (H : F.Carrier Y'')
  {g : Matrix (Y × Y') Y'' ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) g)
  (pH : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass H sort R.ι) (V * Vᴴ))
  (pHH : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (H.tensor H) sort R.ι) (V * Vᴴ))
  {μ : Matrix Y'' (Y'' × Y'') ℂ} {u : Matrix Y'' Unit ℂ}
  (hS : SpecialDaggerFrobeniusMatrix μ u 1)
  (hμ : CodeFamily.Carrier.Hom (H.tensor H) H μ)
  (hu : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) H u)

include hcapG hcupG pE2 pP_QE pP_QPQ pP_UQ pHH in
/-- **The host map is multiplicative** (Section 15): if the corner `p F(V ⊗ Vᵛ) p` lies in the
range of the chart (`hZ`) and the chart carries the product of the host to `c⁻¹` times the composition
of `V ⊗ Vᵛ` (`hM`), the host map carries the product of `E_p = M Mᵛ`, `d = c⁻¹ ev_M`, to the product
of the host. -/
theorem hostMap_mul (hgi : gᴴ * g = 1)
    (hZ : unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      unitRight (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      BimCat.adj (carrierHom R hV hp hG pH pPQ) ≫ carrierHom R hV hp hG pH pPQ =
      unitLeft (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter ≫
      unitRight (BimCat.centralUnit z hz) (carrierData R (P.tensor Q) hV hp pPQ).letter)
    (c : ℂ)
    (hM : g * μ = c⁻¹ • (((1 : Matrix Y Y ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Y') *
      (((1 : Matrix Y Y ℂ) ⊗ₖ (capM ⊗ₖ (1 : Matrix Y' Y' ℂ))) *
        (((1 : Matrix Y Y ℂ) ⊗ₖ CodeFamily.Carrier.assocMat Y' Y Y') *
          (CodeFamily.Carrier.assocMat Y Y' (Y × Y'))ᴴ)) * (g ⊗ₖ g))) :
    ((hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar : _ ⟶ (letterAlg R H hS hV hp hμ hu pH).obj) ▷ _) ≫
      ((letterAlg R H hS hV hp hμ hu pH).obj ◁ (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP
        pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR H hG pH z hz hidem hstar :
          _ ⟶ (letterAlg R H hS hV hp hμ hu pH).obj)) ≫
      (letterAlg R H hS hV hp hμ hu pH).mul =
    (BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c).mul ≫
      (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar : _ ⟶ (letterAlg R H hS hV hp hμ hu pH).obj) := by
  have hGi := carrierHom_iso_of R hV hp P Q pPQ H hG pH hgi
  have hsG : hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR H hG pH z hz hidem hstar ≫ carrierHom R hV hp hG pH pPQ =
      cutTau R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR z hz hidem hstar := by
    dsimp only [hostMap, BimCat.hostS, cutTau]
    rw [Category.assoc]
    exact BimCat.hostTau_comp_adj (BimCat.cutι_iso z hz _ hidem hstar)
      (dualCut_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR z hz hidem hstar)
      (BimCat.cutι_range z hz _ hidem hstar)
      (dualCut_range R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR z hz hidem hstar) rfl hZ
  have hC := (((CodeFamily.Carrier.Hom.assoc P Q (P.tensor Q)).adjoint.comp
    ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc Q P Q))).comp
    ((CodeFamily.Carrier.Hom.id P).kron (hcap.kron (CodeFamily.Carrier.Hom.id Q)))).comp
    ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.hom_unitor Q))
  have hμG : carrierHom R hV hp hμ pHH pH ≫ carrierHom R hV hp hG pH pPQ =
      c⁻¹ • carrierHom R hV hp ((hG.kron hG).comp hC) pHH pPQ :=
    OpenedCarrierData.openedHom_comp_eq_smul _ _ _ c⁻¹ (by exact hM)
  have hsplit : carrierHom R hV hp (hG.kron hG) pHH pE2 ≫
      carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc P Q (P.tensor Q)).adjoint pE2 pP_QE ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.Hom.assoc Q P Q))
        pP_QE pP_QPQ ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (hcap.kron (CodeFamily.Carrier.Hom.id Q)))
        pP_QPQ pP_UQ ≫
      carrierHom R hV hp ((CodeFamily.Carrier.Hom.id P).kron (CodeFamily.Carrier.hom_unitor Q))
        pP_UQ pPQ = carrierHom R hV hp ((hG.kron hG).comp hC) pHH pPQ := by
    simp only [carrierHom_comp]
    exact carrierHom_congr R hV hp _ _ (by simp only [Matrix.mul_assoc]) _ _
  rw [← hsplit] at hμG
  have hnat := carrierTensorIso_natural R hV hp hG hG pH pH pHH pPQ pPQ pE2
  have hKEY := cutTau_mul R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
    pQ_PQ snakeL snakeR hcapG hcupG z hz hidem hstar pE2 pP_QE pP_QPQ pP_UQ
  have key : (hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR H hG pH z hz hidem hstar ▷ _) ≫
      ((carrierData R H hV hp pH).letter ◁ hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ
        pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR H hG pH z hz hidem hstar) ≫
      (carrierTensorIso R H H hV hp pH pH pHH).hom ≫ carrierHom R hV hp hμ pHH pH ≫
        carrierHom R hV hp hG pH pPQ =
      c⁻¹ • ((α_ _ _ _).hom ≫ (_ ◁ (α_ _ _ _).inv) ≫
        (_ ◁ ((BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualEv ▷ _)) ≫
        (_ ◁ (λ_ _).hom) ≫
        hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
          snakeR H hG pH z hz hidem hstar ≫ carrierHom R hV hp hG pH pPQ) := by
    rw [hμG]
    simp only [Linear.comp_smul]
    rw [hsG, reassoc_of% hnat,
      ← MonoidalCategory.tensorHom_def_assoc, tensorHom_comp_tensorHom_assoc, hsG, hKEY]
  have main := congrArg (· ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ)) key
  simp only [Category.assoc, Linear.smul_comp, hGi, Category.comp_id] at main
  have hm : (letterAlg R H hS hV hp hμ hu pH).mul =
      ((carrierTensorIso R H H hV hp pH pH pHH).hom ≫ carrierHom R hV hp hμ pHH pH :
        (letterAlg R H hS hV hp hμ hu pH).obj ⊗ (letterAlg R H hS hV hp hμ hu pH).obj ⟶
          (letterAlg R H hS hV hp hμ hu pH).obj) :=
    letterMul_eq R H hS hV hp hμ hu pH pHH
  rw [hm]
  refine main.trans ?_
  dsimp only [BimCat.cutEnd, BimCat.dualEnd, EndAlgebra.mul]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, Category.assoc]

end Resolution

end SymPlGH.Evaluation.Odd
