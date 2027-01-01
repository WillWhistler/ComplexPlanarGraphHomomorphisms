module

public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeed
public import SymPlGH.Evaluation.Odd.Fine.ShoreHostCurry
public import SymPlGH.Evaluation.Odd.Chains.ChainCornerKeep

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host map on the curries of the corner against the seed (Section 15)

Section 15 (the host isometry `s: M ⊗ Mᵛ → F(Z_R)`), Proof Step 3 ("Y is End(Y)
applied to |.><w|") and Step 4 ("the normalised seed p v … lies in the corner (1) as I ⊗ U w / |U w|").

For the cut wire `M = pW` of an opened carrier `W = F(P)` with the cut seed `v = σ ι^*` (`σ` the opening
of a natural vector `w` of `P`), and a map `ιp = κ F(m) ι^*` into `M` through the opening of a natural
map `m : Y_S → P`:

* `curry_through_coev`: in a monoidal category, the curry `x ⊗ ⟨v|` read through `ι ⊗ ῑ` is
  `ι x ⊗ (coev_W, a)` when `coev_M (ι ⊗ ῑ) = coev_W (p ⊗ 1)`;
* `bra_open`: the opened bra `coev_W (1 ⊗ D)(σ^* ⊗ 1) λ` of the natural vector `w` is the opening of
  the natural vector `l (wᴴ ⊗ 1) cup` of the dual carrier `Q`;
* `hostMap_seedCurry`: the host map sends the curries `x ⊗ ⟨v|` of `ιp` to `c` times `κ F(t)` cut by `p`
  on both sides, when the host chart satisfies `g t = (m ⊗ v') r⁻¹` with `v'` the bra vector of `w`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section Monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The curry against a coevaluation, read through the inclusions**: if
`coev_M (ι ⊗ ι') = coev_W (p ⊗ 1)`, then `x ↦ x ⊗ (coev_M (ι a ⊗ 1) λ)` followed by `ι ⊗ ι' D` is
`x ↦ ι x ⊗ (coev_W (1 ⊗ D)((p a) ⊗ 1) λ)`. -/
theorem curry_through_coev (p : 𝟙_ C ⟶ 𝟙_ C) {Mp M Md W Wd Q : C} (κ : Mp ⟶ M) (ι : M ⟶ W)
    (ι' : Md ⟶ Wd) (D : Wd ⟶ Q) (a : W ⟶ 𝟙_ C) (coevM : 𝟙_ C ⟶ M ⊗ Md) (coevW : 𝟙_ C ⟶ W ⊗ Wd)
    (hcoev : coevM ≫ (ι ⊗ₘ ι') = coevW ≫ (unitLeft p W ▷ Wd)) :
    κ ≫ (ρ_ M).inv ≫ (M ◁ (coevM ≫ ((ι ≫ a) ▷ Md) ≫ (λ_ Md).hom)) ≫ (ι ⊗ₘ (ι' ≫ D)) =
      (κ ≫ ι) ≫ (ρ_ W).inv ≫
        (W ◁ (coevW ≫ (W ◁ D) ≫ ((unitLeft p W ≫ a) ▷ Q) ≫ (λ_ Q).hom)) := by
  have hb : (coevM ≫ ((ι ≫ a) ▷ Md) ≫ (λ_ Md).hom) ≫ ι' ≫ D =
      coevW ≫ (W ◁ D) ≫ ((unitLeft p W ≫ a) ▷ Q) ≫ (λ_ Q).hom := by
    calc (coevM ≫ ((ι ≫ a) ▷ Md) ≫ (λ_ Md).hom) ≫ ι' ≫ D
        = coevM ≫ (ι ⊗ₘ ι') ≫ (a ▷ Wd) ≫ (λ_ Wd).hom ≫ D := by
          simp only [Category.assoc]
          rw [← MonoidalCategory.leftUnitor_naturality_assoc, MonoidalCategory.comp_whiskerRight_assoc,
            ← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.tensorHom_def_assoc]
      _ = coevW ≫ ((unitLeft p W ≫ a) ▷ Wd) ≫ (λ_ Wd).hom ≫ D := by
          rw [reassoc_of% hcoev, MonoidalCategory.comp_whiskerRight_assoc]
      _ = _ := by
          rw [← MonoidalCategory.leftUnitor_naturality, ← MonoidalCategory.whisker_exchange_assoc]
  have e : (M ◁ (coevM ≫ ((ι ≫ a) ▷ Md) ≫ (λ_ Md).hom)) ≫ (ι ⊗ₘ (ι' ≫ D)) =
      (ι ▷ 𝟙_ C) ≫ (W ◁ ((coevM ≫ ((ι ≫ a) ▷ Md) ≫ (λ_ Md).hom) ≫ ι' ≫ D)) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  rw [e, hb, ← MonoidalCategory.rightUnitor_inv_naturality_assoc]
  simp only [Category.assoc]

/-- The left action of `p` on the unit, whiskered and contracted, is the left action of `p`. -/
theorem unitLeft_unit_whisker (p : 𝟙_ C ⟶ 𝟙_ C) (X : C) :
    (unitLeft p (𝟙_ C) ▷ X) ≫ (λ_ X).hom = (λ_ X).hom ≫ unitLeft p X := by
  unfold unitLeft
  monoidal

/-- **The two cuts by `p` of a curry**: `(f p) ⊗ (x p)` followed by `h` is `f ⊗ x` followed by `h` and
the left and the right action of `p`. -/
theorem cut_curry (p : 𝟙_ C ⟶ 𝟙_ C) {A W Q H : C} (f : A ⟶ W) (x : 𝟙_ C ⟶ Q) (h : W ⊗ Q ⟶ H) :
    (f ≫ unitLeft p W) ≫ (ρ_ W).inv ≫ (W ◁ (x ≫ unitLeft p Q)) ≫ h =
      (f ≫ (ρ_ W).inv ≫ (W ◁ x) ≫ h) ≫ unitLeft p H ≫ unitRight p H := by
  rw [comp_unitLeft_eq_comp_unitRight, MonoidalCategory.whiskerLeft_comp,
    ← Chains.MoritaWire.unitRight_tensor]
  have e : unitLeft p W ≫ (ρ_ W).inv ≫ (W ◁ x) = (ρ_ W).inv ≫ (W ◁ x) ≫ unitLeft p (W ⊗ Q) := by
    rw [Chains.MoritaWire.unitLeft_tensor, MonoidalCategory.rightUnitor_inv_naturality_assoc,
      ← MonoidalCategory.whisker_exchange]
  simp only [Category.assoc]
  rw [reassoc_of% e, unitRight_natural, ← Category.assoc (unitLeft p (W ⊗ Q)), unitLeft_natural]
  simp only [Category.assoc]

end Monoidal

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
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card Y : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card Y : ℂ) • 1)

  {Y'' : Type} [Fintype Y''] [DecidableEq Y''] (H : F.Carrier Y'')
  {g : Matrix (Y × Y') Y'' ℂ} (hG : CodeFamily.Carrier.Hom H (P.tensor Q) g)
  (pH : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass H sort R.ι) (V * Vᴴ))
  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)



include hcapG hcupG in
/-- **The opened bra of a natural vector** (Section 15): `coev_W (1 ⊗ D)(σ^* ⊗ 1) λ` for the opening
`σ = U F(w)` of a natural vector `w` of `P` is the opening of the natural vector `l (wᴴ ⊗ 1) cup` of
`Q`. -/
theorem bra_open {w : Matrix Y Unit ℂ} (hw : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P w)
    {v : Matrix Y' Unit ℂ} (hv : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) Q v)
    (hvw : CodeFamily.Carrier.leftUnitorMat Y' * ((wᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM) = v) :
    (carrierData R P hV hp pP).letter.dualCoev ≫ ((carrierData R P hV hp pP).letter ◁
        dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
          snakeL snakeR) ≫
        (BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) ▷
          (carrierData R Q hV hp pQ).letter) ≫ (λ_ _).hom =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ := by
  have hD := dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
    pQP_Q pQ_PQ snakeL snakeR hcapG hcupG
  have hadj : BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) =
      carrierHom R hV hp hw.adjoint pP pU ≫ (unitCarrierIso R hV hp pU).inv := by
    rw [adj_comp_bim]
    change BimCat.adj (carrierHom R hV hp hw pU pP) ≫ (unitCarrierIso R hV hp pU).inv = _
    congr 1
    exact adj_carrierHom R hV hp hw pU pP
  have nat := carrierTensorIso_natural R hV hp hw.adjoint (CodeFamily.Carrier.Hom.id Q) pP pQ pPQ pU pQ pUQ
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat
  have hl := carrierTensorIso_leftUnit R hV hp Q pU pQ pUQ
  have e1 : (carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫ (carrierHom R hV hp hw.adjoint pP pU ▷ (carrierData R Q hV hp pQ).letter) =
      carrierHom R hV hp (hw.adjoint.kron (CodeFamily.Carrier.Hom.id Q)) pPQ pUQ ≫ (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← nat, Iso.inv_hom_id_assoc]
  have e2 : (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV hp pU pQ pUQ).inv ≫ ((unitCarrierIso R hV hp pU).inv ▷ (carrierData R Q hV hp pQ).letter) ≫ (λ_ _).hom =
      carrierHom R hV hp (CodeFamily.Carrier.hom_unitor Q) pUQ pQ := by
    rw [← hl]
    simp only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hD, hadj]
  change ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).inv) ≫ ((carrierHom R hV hp hw.adjoint pP pU ≫ (unitCarrierIso R hV hp pU).inv) ▷ _) ≫
    (λ_ _).hom = _
  rw [MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% e1, e2, carrierHom_comp, carrierHom_comp]
  congr 1
  exact carrierHom_congr R hV hp _ _ (by rw [← hvw, Matrix.mul_assoc]) pU pQ

include hcapG hcupG in
/-- **The host map on the curries of the corner against the seed** (Section 15): for the cut
seed `σ ι^*` (`σ = U F(w)`, `w` natural), a map `κ F(m) ι^*` into the cut wire through the opening of a
natural map `m: Y_S → P`, and a natural `t : Y_S → H` with `g t = (m ⊗ v') r⁻¹` (`v'` the bra vector
of `w` in the dual carrier `Q`), the host map sends the curries `x ⊗ ⟨σ ι^*|` to `c κ F(t)` cut by `p`
on both sides. -/
theorem hostMap_seedCurry (hgi : gᴴ * g = 1) (c : ℂ) {w : Matrix Y Unit ℂ}
    (hw : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) P w)
    {v : Matrix Y' Unit ℂ} (hv : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) Q v)
    (hvw : CodeFamily.Carrier.leftUnitorMat Y' * ((wᴴ ⊗ₖ (1 : Matrix Y' Y' ℂ)) * cupM) = v)
    {Ys : Type} [Fintype Ys] [DecidableEq Ys] (Yc : F.Carrier Ys)
    (pY : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Yc sort R.ι) (V * Vᴴ))
    (pYU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (Yc.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
    (pYQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Yc.tensor Q) sort R.ι) (V * Vᴴ))
    {m : Matrix Y Ys ℂ} (hm : CodeFamily.Carrier.Hom Yc P m) {t : Matrix Y'' Ys ℂ}
    (ht : CodeFamily.Carrier.Hom Yc H t)
    (hT : g * t = (m ⊗ₖ v) * (CodeFamily.Carrier.rightUnitorMat Ys)ᴴ)
    {Mp : BimCat (cornerRefFrobenius hV)} (κ : Mp ⟶ (carrierData R Yc hV hp pY).letter) :
    (BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c).seedCurry
        (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) ≫
          BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar))
        (κ ≫ carrierHom R hV hp hm pY pP ≫
          BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) ≫
      hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR H hG pH z hz hidem hstar =
    c • (κ ≫ carrierHom R hV hp ht pY pH ≫
      unitLeft (BimCat.centralUnit z hz) (carrierData R H hV hp pH).letter ≫
      unitRight (BimCat.centralUnit z hz) (carrierData R H hV hp pH).letter) := by
  have hGi : carrierHom R hV hp hG pH pPQ ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ) = 𝟙 _ :=
    carrierHom_iso_of R hV hp P Q pPQ H hG pH hgi
  have hadjv : BimCat.adj (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) ≫
      BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) =
      BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar ≫
        BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) := by
    rw [adj_comp_bim, BimCat.adj_adj_host]
  have hunit : (BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c).unit =
      c • (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualCoev := rfl
  have hmap : hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR H hG pH z hz hidem hstar =
      (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar ⊗ₘ
        (BimCat.conjHom (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar) ≫
          dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
            pQ_PQ snakeL snakeR)) ≫
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ) := by
    dsimp only [hostMap, BimCat.hostS, BimCat.hostTau, dualCut]
    simp only [Category.assoc]
  have hadjv' : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) ≫
        BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) =
      BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar ≫
        BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) := hadjv
  unfold EndAlgebra.seedCurry EndAlgebra.bra
  dsimp only [BimCat.cutEnd, BimCat.dualEnd]
  rw [hmap]
  erw [hadjv']
  simp only [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  congr 1
  have hc := curry_through_coev (BimCat.centralUnit (F := cornerRefFrobenius hV) z hz)
    (κ ≫ carrierHom R hV hp hm pY pP ≫
      BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar))
    (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)
    (BimCat.conjHom (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar))
    (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR)
    (BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP)) _ _
    (cutCoev_incl (R := R) (hV := hV) (hp := hp) (P := P) (pP := pP) (z := z) (hz := hz)
      (hidem := hidem) (hstar := hstar))
  have hc' := congrArg (· ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫
    BimCat.adj (carrierHom R hV hp hG pH pPQ)) hc
  simp only [Category.assoc] at hc' ⊢
  refine hc'.trans ?_
  simp only [← Category.assoc]
  simp only [Category.assoc]
  have hb := bra_open R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR hcapG hcupG hw hv hvw
  have hp1 : unitLeft (BimCat.centralUnit (F := cornerRefFrobenius hV) z hz) (carrierData R P hV hp pP).letter ≫
      BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) =
      BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP) ≫
        unitLeft (BimCat.centralUnit z hz) (𝟙_ _) :=
    unitLeft_natural _ _
  have hinner : (carrierData R P hV hp pP).letter.dualCoev ≫ ((carrierData R P hV hp pP).letter ◁
      dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) ≫
      ((unitLeft (BimCat.centralUnit (F := cornerRefFrobenius hV) z hz) (carrierData R P hV hp pP).letter ≫
        BimCat.adj ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hw pU pP)) ▷ _) ≫ (λ_ _).hom =
      ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ) ≫
        unitLeft (BimCat.centralUnit z hz) (carrierData R Q hV hp pQ).letter := by
    rw [hp1, MonoidalCategory.comp_whiskerRight, Category.assoc, unitLeft_unit_whisker, ← hb]
    simp only [Category.assoc]
  rw [hinner]
  have hι : BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar) ≫
      BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar =
      unitLeft (BimCat.centralUnit z hz) (carrierData R P hV hp pP).letter :=
    BimCat.cutι_range z hz _ hidem hstar
  rw [reassoc_of% hι]
  have hcc := cut_curry (BimCat.centralUnit (F := cornerRefFrobenius hV) z hz)
    (κ ≫ carrierHom R hV hp hm pY pP) ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ)
    ((carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ))
  simp only [Category.assoc] at hcc ⊢
  rw [hcc]
  -- the curry of `F(m)` against the opened bra
  have nat1 := carrierTensorIso_natural R hV hp hm (CodeFamily.Carrier.Hom.id Q) pY pQ pYQ pP pQ pPQ
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat1
  have nat2 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id Yc) hv pY pU pYU pY pQ pYQ
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat2
  have hru := carrierTensorIso_rightUnit' R hV hp Yc pU pY pYU
  have hgt : carrierHom R hV hp ht pY pH ≫ carrierHom R hV hp hG pH pPQ =
      carrierHom R hV hp (((CodeFamily.Carrier.hom_rightUnitor Yc).adjoint.comp
        ((CodeFamily.Carrier.Hom.id Yc).kron hv)).comp (hm.kron (CodeFamily.Carrier.Hom.id Q))) pY pPQ := by
    rw [carrierHom_comp]
    refine carrierHom_congr R hV hp _ _ ?_ pY pPQ
    rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have core : κ ≫ carrierHom R hV hp hm pY pP ≫ (ρ_ _).inv ≫
        (_ ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ)) ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ) =
      κ ≫ carrierHom R hV hp ht pY pH := by
    calc κ ≫ carrierHom R hV hp hm pY pP ≫ (ρ_ _).inv ≫
          (_ ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hv pU pQ)) ≫
          (carrierTensorIso R P Q hV hp pP pQ pPQ).hom ≫ BimCat.adj (carrierHom R hV hp hG pH pPQ)
        = κ ≫ ((ρ_ _).inv ≫ (_ ◁ (unitCarrierIso R hV hp pU).hom) ≫
            (carrierTensorIso R Yc (CodeFamily.Carrier.unitC F) hV hp pY pU pYU).hom) ≫
            carrierHom R hV hp ((CodeFamily.Carrier.Hom.id Yc).kron hv) pYU pYQ ≫
            carrierHom R hV hp (hm.kron (CodeFamily.Carrier.Hom.id Q)) pYQ pPQ ≫
            BimCat.adj (carrierHom R hV hp hG pH pPQ) := by
          simp only [Category.assoc]
          congr 1
          rw [MonoidalCategory.rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whisker_exchange_assoc,
            ← reassoc_of% nat1, MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% nat2]
      _ = κ ≫ carrierHom R hV hp ht pY pH := by
          rw [hru, carrierHom_comp_assoc R hV hp, carrierHom_comp_assoc R hV hp, ← hgt, Category.assoc, hGi,
            Category.comp_id]
  rw [reassoc_of% core]

end Resolution

end SymPlGH.Evaluation.Odd
