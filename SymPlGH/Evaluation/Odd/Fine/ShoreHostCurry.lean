module

public import SymPlGH.Evaluation.Odd.Fine.ShoreHostSeed
public import SymPlGH.Evaluation.Odd.Chains.CornerCurry
public import SymPlGH.Evaluation.Odd.Structure.OuterWireAct

@[expose] public section

attribute [local simp] Function.swap

/-!
# The host map on the curry of the corner action (Section 15)

Lemma 15.16 (the host isometry `s : M ⊗ Mᵛ → F(Z_R)`) and its proof: A sits in E_p as the left action of the
opened fine algebra, and the host passage maps D ⊗ A onto A ⊗ D by the opened R_L.

* `curry_corner_tensor`: in a monoidal category, the curry of the corner `(k ⊗ ι) λ ι^*` of a left
  action `λ : D ⊗ W → W`, read through `ι ⊗ ι'`, is `k` followed by the curry of `λ` against the
  coevaluation of `W`, when `ι ι^*` is the left action of a unit projection `p`, `k` lies in the
  range of `p`, `p` commutes with `D`, and `coev_M (ι ⊗ ι') = coev_W (p ⊗ 1)`;
* `hostMap_curry`: the host map `s` sends the curry of the corner action of `E ⊆ F(D)` on the cut
  wire to `d ↦ Φ(d ⊗ η_A)`, the inclusion of `F(D)` into `F(D ⊗ A)` at the unit of `A`, when the chart
  `G` of the host `D ⊗ A` satisfies `G (1 ⊗ η_A) = c (act ⊗ 1) a (1 ⊗ cup)` with `c` the scalar of the
  unit `c coev_M` of `E_p`. This is the hypothesis `hj` of the host square `ShoreHost.host_RL`.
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

/-- **The curry of a corner action, read through the inclusions.** -/
theorem curry_corner_tensor (p : 𝟙_ C ⟶ 𝟙_ C) {E Dc W M Md Wd : C} (k : E ⟶ Dc)
    (hk : k ≫ unitLeft p Dc = k) (hpD : UnitCommutes p Dc) (ι : M ⟶ W) (ιa : W ⟶ M)
    (hr : ιa ≫ ι = unitLeft p W) (ι' : Md ⟶ Wd) (coevM : 𝟙_ C ⟶ M ⊗ Md) (coevW : 𝟙_ C ⟶ W ⊗ Wd)
    (hcoev : coevM ≫ (ι ⊗ₘ ι') = coevW ≫ (unitLeft p W ▷ Wd)) (lam : Dc ⊗ W ⟶ W) :
    (ρ_ E).inv ≫ (E ◁ coevM) ≫ (α_ E M Md).inv ≫ (((k ▷ M) ≫ (Dc ◁ ι) ≫ lam ≫ ιa) ▷ Md) ≫
        (ι ⊗ₘ ι') =
      k ≫ (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ (α_ Dc W Wd).inv ≫ (lam ▷ Wd) := by
  have h1 : ((k ▷ M) ≫ (Dc ◁ ι) ≫ lam ≫ ιa) ≫ ι = (k ⊗ₘ ι) ≫ lam := by
    simp only [Category.assoc]
    rw [hr, ← unitLeft_natural, ← unitLeft_whiskerRight, ← MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, hk, MonoidalCategory.tensorHom_def', Category.assoc]
  have h2 : (((k ▷ M) ≫ (Dc ◁ ι) ≫ lam ≫ ιa) ▷ Md) ≫ (ι ⊗ₘ ι') =
      ((k ⊗ₘ ι) ⊗ₘ ι') ≫ (lam ▷ Wd) := by
    rw [← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom, h1, Category.id_comp,
      ← Category.comp_id ι', ← tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id, Category.comp_id]
  have h3 : (Dc ◁ unitLeft p W) = unitLeft p Dc ▷ W := by
    rw [whiskerLeft_unitLeft, ← unitLeft_eq_unitRight hpD]
  have h4 : (α_ E M Md).inv ≫ ((k ⊗ₘ ι) ⊗ₘ ι') = (k ⊗ₘ (ι ⊗ₘ ι')) ≫ (α_ Dc W Wd).inv :=
    (MonoidalCategory.associator_inv_naturality k ι ι').symm
  have h5 : (E ◁ coevM) ≫ (k ⊗ₘ (ι ⊗ₘ ι')) = k ⊗ₘ (coevW ≫ (unitLeft p W ▷ Wd)) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hcoev]
  have h6 : (ρ_ E).inv ≫ (k ⊗ₘ (coevW ≫ (unitLeft p W ▷ Wd))) =
      k ≫ (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ (Dc ◁ (unitLeft p W ▷ Wd)) := by
    rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.rightUnitor_inv_naturality_assoc,
      MonoidalCategory.whiskerLeft_comp]
  have h7 : (Dc ◁ (unitLeft p W ▷ Wd)) ≫ (α_ Dc W Wd).inv =
      (α_ Dc W Wd).inv ≫ ((unitLeft p Dc ▷ W) ▷ Wd) := by
    rw [MonoidalCategory.associator_inv_naturality_middle, h3]
  have h8 : (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ (α_ Dc W Wd).inv ≫ ((unitLeft p Dc ▷ W) ▷ Wd) =
      unitLeft p Dc ≫ (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ (α_ Dc W Wd).inv := by
    rw [← MonoidalCategory.associator_inv_naturality_left, MonoidalCategory.whisker_exchange_assoc,
      MonoidalCategory.rightUnitor_inv_naturality_assoc]
  calc _ = (ρ_ E).inv ≫ ((E ◁ coevM) ≫ (k ⊗ₘ (ι ⊗ₘ ι'))) ≫ (α_ Dc W Wd).inv ≫ (lam ▷ Wd) := by
        rw [h2, reassoc_of% h4]; simp only [Category.assoc]
    _ = k ≫ (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ ((Dc ◁ (unitLeft p W ▷ Wd)) ≫ (α_ Dc W Wd).inv) ≫
          (lam ▷ Wd) := by
        rw [h5, reassoc_of% h6]; simp only [Category.assoc]
    _ = (k ≫ unitLeft p Dc) ≫ (ρ_ Dc).inv ≫ (Dc ◁ coevW) ≫ (α_ Dc W Wd).inv ≫ (lam ▷ Wd) := by
        rw [h7]; simp only [Category.assoc]; rw [reassoc_of% h8]
    _ = _ := by rw [hk]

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

  (z : cornerAlg hV) (hz : ∀ a, z * a = a * z) (hidem : z * z = z) (hstar : star z = z)

variable {Z Ya : Type} [Fintype Z] [DecidableEq Z] [Fintype Ya] [DecidableEq Ya]
  (Dc : F.Carrier Z) (Ac : F.Carrier Ya)
  {act : Matrix Y (Z × Y) ℂ} (hact : CodeFamily.Carrier.Hom (Dc.tensor P) P act)
  {uA : Matrix Ya Unit ℂ} (huA : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) Ac uA)
  {gA : Matrix (Y × Y') (Z × Ya) ℂ} (hGc : CodeFamily.Carrier.Hom (Dc.tensor Ac) (P.tensor Q) gA)
  (pD : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Dc sort R.ι) (V * Vᴴ))
  (pA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Ac sort R.ι) (V * Vᴴ))
  (pDA : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Dc.tensor Ac) sort R.ι) (V * Vᴴ))
  (pDU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Dc.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pDP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Dc.tensor P) sort R.ι) (V * Vᴴ))
  (pD_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Dc.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (pDP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Dc.tensor P).tensor Q) sort R.ι) (V * Vᴴ))

include hcup hact in
/-- The natural map `D → P ⊗ Q`, `d ↦ (act ⊗ 1) a (d ⊗ cup)`, of the opened curry of `act`. -/
theorem hom_curryAct :
    CodeFamily.Carrier.Hom Dc (P.tensor Q)
      ((act ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (CodeFamily.Carrier.assocMat Z Y Y' *
        (((1 : Matrix Z Z ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z)ᴴ))) :=
  (((CodeFamily.Carrier.hom_rightUnitor Dc).adjoint.comp
    ((CodeFamily.Carrier.Hom.id Dc).kron hcup)).comp (CodeFamily.Carrier.Hom.assoc Dc P Q)).comp
    (hact.kron (CodeFamily.Carrier.Hom.id Q))

include hcapG hcupG pDU pD_PQ pDP_Q in
/-- **The opened curry of an action against the genuine coevaluation**:
`ρ⁻¹ (F(D) ◁ coev_W) α⁻¹ (λ ▷ Wᵛ) (W ◁ D) Φ = F((act ⊗ 1) a (1 ⊗ cup) r⁻¹)`, for `λ` the opening of
`act` and `D : Wᵛ ≅ F(Q)` the unitary dual map. -/
theorem curryAct_open :
    (ρ_ (carrierData R Dc hV hp pD).letter).inv ≫
        ((carrierData R Dc hV hp pD).letter ◁ (carrierData R P hV hp pP).letter.dualCoev) ≫
        (α_ _ _ _).inv ≫ (openedTensorHom R hV hp hact pD pP pDP pP ▷ _) ≫
        ((carrierData R P hV hp pP).letter ◁ dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP
          pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR) ≫
        (carrierTensorIso R P Q hV hp pP pQ pPQ).hom =
      carrierHom R hV hp (hom_curryAct P Q hcup Dc hact) pD pPQ := by
  set W := (carrierData R P hV hp pP).letter with hW
  set FD := (carrierData R Dc hV hp pD).letter with hFD
  set Dd := dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
    pQ_PQ snakeL snakeR with hDd
  set Φ := carrierTensorIso R P Q hV hp pP pQ pPQ with hΦd
  have hD : W.dualCoev ≫ (W ◁ Dd) = (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ ≫
      Φ.inv :=
    dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
      snakeL snakeR hcapG hcupG
  have nat1 := carrierTensorIso_natural R hV hp hact (CodeFamily.Carrier.Hom.id Q) pDP pQ pDP_Q pP pQ pPQ
  rw [carrierHom_id, MonoidalCategory.tensorHom_id] at nat1
  have nat2 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id Dc) hcup pD pU pDU pD pPQ pD_PQ
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat2
  have hass := carrierTensorIso_assoc' R hV hp Dc P Q pD pP pQ pDP pPQ pDP_Q pD_PQ
  have hru := carrierTensorIso_rightUnit' R hV hp Dc pU pD pDU
  have e1 : (α_ FD W (carrierData R Q hV hp pQ).letter).inv ≫
      ((carrierTensorIso R Dc P hV hp pD pP pDP).hom ▷ _) ≫
      (carrierTensorIso R (Dc.tensor P) Q hV hp pDP pQ pDP_Q).hom =
      (FD ◁ Φ.hom) ≫ (carrierTensorIso R Dc (P.tensor Q) hV hp pD pPQ pD_PQ).hom ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc Dc P Q) pD_PQ pDP_Q := by
    rw [← hass, Iso.inv_hom_id_assoc]
  calc _ = (ρ_ FD).inv ≫ (FD ◁ (W.dualCoev ≫ (W ◁ Dd))) ≫ (α_ _ _ _).inv ≫
        ((openedTensorHom R hV hp hact pD pP pDP pP) ▷ _) ≫ Φ.hom := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        congr 2
        rw [← MonoidalCategory.whisker_exchange_assoc,
          ← MonoidalCategory.associator_inv_naturality_right_assoc]
    _ = (ρ_ FD).inv ≫ (FD ◁ (unitCarrierIso R hV hp pU).hom) ≫
        (FD ◁ carrierHom R hV hp hcup pU pPQ) ≫ (FD ◁ Φ.inv) ≫ (α_ _ _ _).inv ≫
        ((carrierTensorIso R Dc P hV hp pD pP pDP).hom ▷ _) ≫
        (carrierTensorIso R (Dc.tensor P) Q hV hp pDP pQ pDP_Q).hom ≫
        carrierHom R hV hp (hact.kron (CodeFamily.Carrier.Hom.id Q)) pDP_Q pPQ := by
        rw [hD]
        unfold openedTensorHom
        simp only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
        rw [← nat1]
    _ = ((ρ_ FD).inv ≫ (FD ◁ (unitCarrierIso R hV hp pU).hom) ≫
        (carrierTensorIso R Dc (CodeFamily.Carrier.unitC F) hV hp pD pU pDU).hom) ≫
        carrierHom R hV hp ((CodeFamily.Carrier.Hom.id Dc).kron hcup) pDU pD_PQ ≫
        carrierHom R hV hp (CodeFamily.Carrier.Hom.assoc Dc P Q) pD_PQ pDP_Q ≫
        carrierHom R hV hp (hact.kron (CodeFamily.Carrier.Hom.id Q)) pDP_Q pPQ := by
        rw [reassoc_of% e1]
        simp only [Category.assoc]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc FD Φ.inv Φ.hom, Iso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% nat2]
    _ = _ := by
        rw [hru, carrierHom_comp, carrierHom_comp, carrierHom_comp]
        exact carrierHom_congr R hV hp _ _ (by simp only [Matrix.mul_assoc]) pD pPQ


include huA in
/-- The natural map `D → D ⊗ A`, `d ↦ d ⊗ η_A`. -/
theorem hom_unitSlice :
    CodeFamily.Carrier.Hom Dc (Dc.tensor Ac)
      (((1 : Matrix Z Z ℂ) ⊗ₖ uA) * (CodeFamily.Carrier.rightUnitorMat Z)ᴴ) :=
  (CodeFamily.Carrier.hom_rightUnitor Dc).adjoint.comp ((CodeFamily.Carrier.Hom.id Dc).kron huA)

include pDU in
/-- **The opened unit slice**: `ρ⁻¹ (F(D) ◁ U F(η_A)) Φ = F((1 ⊗ η_A) r⁻¹)`. -/
theorem unitSlice_open :
    (ρ_ (carrierData R Dc hV hp pD).letter).inv ≫
        ((carrierData R Dc hV hp pD).letter ◁
          ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp huA pU pA)) ≫
        (carrierTensorIso R Dc Ac hV hp pD pA pDA).hom =
      carrierHom R hV hp (hom_unitSlice Dc Ac huA) pD pDA := by
  have nat3 := carrierTensorIso_natural R hV hp (CodeFamily.Carrier.Hom.id Dc) huA pD pU pDU pD pA pDA
  rw [carrierHom_id, MonoidalCategory.id_tensorHom] at nat3
  have hru := carrierTensorIso_rightUnit' R hV hp Dc pU pD pDU
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← nat3, ← Category.assoc, ← Category.assoc,
    Category.assoc (ρ_ _).inv, hru, carrierHom_comp]

/-- **The genuine coevaluation of the cut wire, read through the inclusions**:
`coev_M (ι ⊗ ῑ) = coev_W (p ⊗ 1)`. -/
theorem cutCoev_incl :
    (BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar).dualCoev ≫
        (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar ⊗ₘ
          BimCat.conjHom (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) =
      (carrierData R P hV hp pP).letter.dualCoev ≫
        (unitLeft (BimCat.centralUnit z hz) (carrierData R P hV hp pP).letter ▷
          BimCat.dualObj (carrierData R P hV hp pP).letter) := by
  set W := (carrierData R P hV hp pP).letter with hW
  set ι := BimCat.cutι z hz W hidem hstar with hι
  let pc := BimCat.centralUnit (F := cornerRefFrobenius hV) z hz
  have hιr : BimCat.adj ι ≫ ι = unitLeft pc W := BimCat.cutι_range z hz W hidem hstar
  have hcr : BimCat.adj (BimCat.conjHom ι) ≫ BimCat.conjHom ι = unitRight pc (BimCat.dualObj W) := by
    apply BimCat.mat_injective
    rw [BimCat.mat_conjHom_range, BimCat.cutι_range, BimCat.mat_unitLeft, BimCat.mat_unitRight]
    rfl
  have hconj := Chains.BimCat.dualCoev_conj ι (BimCat.cutι_iso z hz W hidem hstar)
  have hp2 : pc ≫ pc = pc := BimCat.centralUnit_idem z hz hidem
  have hll : unitLeft pc W ≫ unitLeft pc W = unitLeft pc W := unitLeft_idem' hp2 W
  rw [← hconj, Category.assoc, tensorHom_comp_tensorHom, hιr, hcr, MonoidalCategory.tensorHom_def,
    ← Chains.MoritaWire.unitRight_tensor, ← unitRight_natural, ← Category.assoc,
    ← comp_unitLeft_eq_comp_unitRight, Category.assoc, Chains.MoritaWire.unitLeft_tensor,
    ← MonoidalCategory.comp_whiskerRight, hll]

include hcapG hcupG pDU pD_PQ pDP_Q in
/-- **The host map on the curry of the corner action** (Section 15; the hypothesis `hj`
of `ShoreHost.host_RL`): for the corner `E ⊆ F(D)` (`k` an isometry onto the range of the central
unit `p`, which commutes with `F(D)`) acting on the cut wire by the corner of the opened action `λ` of
`act`, and a host chart of `D ⊗ A` with `G (1 ⊗ η_A) = c (act ⊗ 1) a (1 ⊗ cup)` (`c` the scalar of the
unit `c coev_M` of `E_p`), the host map sends the curry of the corner action to `d ↦ Φ(d ⊗ η_A)`. -/
theorem hostMap_curry (hgi : gAᴴ * gA = 1) (c : ℂ) {E : BimCat (cornerRefFrobenius hV)}
    (kE : E ⟶ (carrierData R Dc hV hp pD).letter) (kiso : kE ≫ BimCat.adj kE = 𝟙 E)
    (krange : BimCat.adj kE ≫ kE =
      unitLeft (BimCat.centralUnit z hz) (carrierData R Dc hV hp pD).letter)
    (hpD : UnitCommutes (BimCat.centralUnit z hz) (carrierData R Dc hV hp pD).letter)
    (hGA : gA * ((1 : Matrix Z Z ℂ) ⊗ₖ uA) =
      c • ((act ⊗ₖ (1 : Matrix Y' Y' ℂ)) * CodeFamily.Carrier.assocMat Z Y Y' *
        ((1 : Matrix Z Z ℂ) ⊗ₖ cupM))) :
    EndAlgebra.FrobeniusProbe.curryOf
        (A := BimCat.cutEnd z hz (carrierData R P hV hp pP).letter hidem hstar c)
        ((kE ▷ BimCat.cutObj z hz (carrierData R P hV hp pP).letter hidem hstar) ≫
          ((carrierData R Dc hV hp pD).letter ◁
            BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar) ≫
          openedTensorHom R hV hp hact pD pP pDP pP ≫
          BimCat.adj (BimCat.cutι z hz (carrierData R P hV hp pP).letter hidem hstar)) ≫
      hostMap R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
        snakeR (Dc.tensor Ac) hGc pDA z hz hidem hstar =
    kE ≫ (ρ_ _).inv ≫ ((carrierData R Dc hV hp pD).letter ◁
      ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp huA pU pA)) ≫
      (carrierTensorIso R Dc Ac hV hp pD pA pDA).hom := by
  set W := (carrierData R P hV hp pP).letter with hW
  set ι := BimCat.cutι z hz W hidem hstar with hι
  set Dd := dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
    pQ_PQ snakeL snakeR with hDd
  set Φ := carrierTensorIso R P Q hV hp pP pQ pPQ with hΦd
  set G := carrierHom R hV hp hGc pDA pPQ with hGd
  let pc := BimCat.centralUnit (F := cornerRefFrobenius hV) z hz
  have hGi : G ≫ BimCat.adj G = 𝟙 _ := carrierHom_iso_of R hV hp P Q pPQ (Dc.tensor Ac) hGc pDA hgi
  have hk : kE ≫ unitLeft pc (carrierData R Dc hV hp pD).letter = kE := by
    rw [← krange, ← Category.assoc, kiso, Category.id_comp]
  have hM : gA * (((1 : Matrix Z Z ℂ) ⊗ₖ uA) * (CodeFamily.Carrier.rightUnitorMat Z)ᴴ) =
      c • ((act ⊗ₖ (1 : Matrix Y' Y' ℂ)) * (CodeFamily.Carrier.assocMat Z Y Y' *
        (((1 : Matrix Z Z ℂ) ⊗ₖ cupM) * (CodeFamily.Carrier.rightUnitorMat Z)ᴴ))) := by
    rw [← Matrix.mul_assoc, hGA, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hFG : carrierHom R hV hp (hom_unitSlice Dc Ac huA) pD pDA ≫ G =
      c • carrierHom R hV hp (hom_curryAct P Q hcup Dc hact) pD pPQ :=
    OpenedCarrierData.openedHom_comp_eq_smul _ _ _ c hM
  have hRHS : kE ≫ (ρ_ (carrierData R Dc hV hp pD).letter).inv ≫ ((carrierData R Dc hV hp pD).letter ◁ ((unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp huA pU pA)) ≫
      (carrierTensorIso R Dc Ac hV hp pD pA pDA).hom =
      c • (kE ≫ carrierHom R hV hp (hom_curryAct P Q hcup Dc hact) pD pPQ ≫ BimCat.adj G) := by
    rw [unitSlice_open (R := R) (hV := hV) (hp := hp) (Dc := Dc) (Ac := Ac) (huA := huA) (pD := pD)
      (pA := pA) (pDA := pDA) (pU := pU) (pDU := pDU), ← Category.comp_id
      (carrierHom R hV hp (hom_unitSlice Dc Ac huA) pD pDA), ← hGi, reassoc_of% hFG, Linear.smul_comp,
      Linear.comp_smul]
  have hgen := curry_corner_tensor pc kE hk hpD ι (BimCat.adj ι) (BimCat.cutι_range z hz W hidem hstar)
    (BimCat.conjHom ι) _ _ (cutCoev_incl (R := R) (hV := hV) (hp := hp) (P := P) (pP := pP) (z := z) (hz := hz)
      (hidem := hidem) (hstar := hstar))
    (openedTensorHom R hV hp hact pD pP pDP pP)
  have hopen := curryAct_open (R := R) (hV := hV) (hp := hp) (P := P) (Q := Q) (hcap := hcap)
    (hcup := hcup) (pP := pP) (pQ := pQ) (pU := pU) (pPQ := pPQ) (pQP := pQP) (pUP := pUP) (pPU := pPU)
    (pUQ := pUQ) (pQU := pQU) (pPQ_P := pPQ_P) (pP_QP := pP_QP) (pQP_Q := pQP_Q) (pQ_PQ := pQ_PQ)
    (snakeL := snakeL) (snakeR := snakeR) (hcapG := hcapG) (hcupG := hcupG) (Dc := Dc) (hact := hact)
    (pD := pD) (pDU := pDU) (pDP := pDP) (pD_PQ := pD_PQ) (pDP_Q := pDP_Q)
  rw [hRHS]
  change ((ρ_ E).inv ≫ (E ◁ (c • (BimCat.cutObj z hz W hidem hstar).dualCoev)) ≫ (α_ _ _ _).inv ≫
      (((kE ▷ BimCat.cutObj z hz W hidem hstar) ≫ ((carrierData R Dc hV hp pD).letter ◁ ι) ≫ openedTensorHom R hV hp hact pD pP pDP pP ≫
        BimCat.adj ι) ▷ _)) ≫ ((ι ⊗ₘ (BimCat.conjHom ι ≫ Dd)) ≫ Φ.hom) ≫ BimCat.adj G = _
  rw [MonoidalLinear.whiskerLeft_smul]
  simp only [Linear.smul_comp, Linear.comp_smul]
  congr 1
  have e : (ι ⊗ₘ (BimCat.conjHom ι ≫ Dd)) = (ι ⊗ₘ BimCat.conjHom ι) ≫ (W ◁ Dd) := by
    rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e]
  simp only [Category.assoc]
  rw [reassoc_of% hgen]
  rw [reassoc_of% hopen]

end Resolution

end SymPlGH.Evaluation.Odd
