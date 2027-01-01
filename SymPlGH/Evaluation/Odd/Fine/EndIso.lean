module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDualUnitary
public import SymPlGH.Evaluation.Odd.Fine.OpenedMiddleAction
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Decision.Spaces.Pair.UnitAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# `W Wᵛ ≅ F(V ⊗ Vᵛ)` and `Wᵛ W ≅ F(Vᵛ ⊗ V)` (Lemmas 13.19 and 15.17; Section 44)

Lemma 13.19 (the opening is strong monoidal and keeps duals), Lemma 15.17
(`E_s = F(V_s) ⊗_K F(V_s)ᵛ = F(End V_s)`), Section 44 (`Y Yᵛ = End_K(Y)`, and the inclusions of the
algebras by their left actions into `W Wᵛ` and `Wᵛ W`), Lemma 15.16 (the middle action of a position).

For a carrier `P` with a dual carrier `Q` (a natural cap `Q ⊗ P → ℂ` and cup `ℂ → P ⊗ Q` with the snake identities and
the Grams of a coordinate copy), opened at a passing component, with the unitary dual map `ψ : F(P)ᵛ → F(Q)`
(`dualCarrierHom`):

* `Chains.BimCat.conjBy E p = E p E^*`: the conjugate of an endomorphism by a unitary, with its idempotence, adjoint,
  commutation and expectation laws (`conjBy_idem`, `conjBy_adj`, `conjBy_comm`, `conjBy_exp`, `conjBy_fix`);
* `endIsoL := (1 ⊗ ψ) Φ_(P,Q) : F(P) ⊗ F(P)ᵛ → F(P ⊗ Q)` and `endIsoR := (ψ ⊗ 1) Φ_(Q,P) : F(P)ᵛ ⊗ F(P) → F(Q ⊗ P)`,
  unitary (`endIsoL_iso`, `endIsoL_coiso`, `endIsoR_iso`, `endIsoR_coiso`);
* `dualCoev_endIsoL`: the genuine coevaluation goes to the opened cup; `adjDualEv_endIsoR`: the adjoint of the genuine
  evaluation goes to the opened adjoint cap;
* `endIsoL_mid`, `endIsoR_mid`: the middle cut by `z` (the right action of `z` on the first factor) goes to the right
  action of `z` on the first factor of the opened tensor product, read on `F(P ⊗ Q)` through `Φ` (the form of
  `carrierTensorIso_middle` and `OuterOpening.position_middle`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Conj

variable {X Y : BimCat F} (E : X ⟶ Y) (hE : E ≫ adj E = 𝟙 X) (hE' : adj E ≫ E = 𝟙 Y)

/-- **The conjugate of an endomorphism by a unitary**: `E p E^*`. -/
abbrev conjBy (p : Y ⟶ Y) : X ⟶ X := E ≫ p ≫ adj E

include hE' in
/-- Conjugation of an idempotent by an isomorphism is idempotent. -/
theorem conjBy_idem {p : Y ⟶ Y} (hp : p ≫ p = p) : conjBy E p ≫ conjBy E p = conjBy E p := by
  simp only [Category.assoc]
  rw [← Category.assoc (adj E) E, hE', Category.id_comp, ← Category.assoc p p, hp]

/-- Conjugation of a self-adjoint map by a unitary is self-adjoint. -/
theorem conjBy_adj {p : Y ⟶ Y} (hp : adj p = p) : adj (conjBy E p) = conjBy E p := by
  rw [adj_comp', adj_comp', adj_adj_bim, hp, Category.assoc]

include hE hE' in
/-- An endomorphism carried by `E` to one commuting with `p` commutes with `E p E^*`. -/
theorem conjBy_comm {m : X ⟶ X} {m' : Y ⟶ Y} (hm : m ≫ E = E ≫ m') {p : Y ⟶ Y} (hc : m' ≫ p = p ≫ m') :
    m ≫ conjBy E p = conjBy E p ≫ m := by
  have h1 : adj E ≫ m = m' ≫ adj E := by
    calc adj E ≫ m = adj E ≫ m ≫ E ≫ adj E := by rw [hE, Category.comp_id]
      _ = adj E ≫ E ≫ m' ≫ adj E := by rw [← Category.assoc m E, hm, Category.assoc]
      _ = m' ≫ adj E := by rw [← Category.assoc (adj E) E, hE', Category.id_comp]
  unfold conjBy
  rw [← Category.assoc m E, hm, Category.assoc, ← Category.assoc m' p, hc, Category.assoc, Category.assoc,
    Category.assoc, h1]

include hE' in
/-- **An expectation transported by a unitary.** -/
theorem conjBy_exp {m : X ⟶ X} {m' : Y ⟶ Y} (hm : m ≫ E = E ≫ m') {p : Y ⟶ Y} {c : ℂ}
    (he : p ≫ m' ≫ p = c • p) : conjBy E p ≫ m ≫ conjBy E p = c • conjBy E p := by
  unfold conjBy
  simp only [Category.assoc]
  rw [← Category.assoc m E, hm, Category.assoc, ← Category.assoc (adj E) E, hE', Category.id_comp,
    ← Category.assoc m' p, ← Category.assoc p (m' ≫ p)]
  rw [he, Linear.smul_comp, Linear.comp_smul]

include hE in
/-- **A state carried by `E` into the range of `p` is fixed by `E p E^*`.** -/
theorem conjBy_fix {Z : BimCat F} {c : Z ⟶ X} {c' : Z ⟶ Y} (hc : c ≫ E = c') {p : Y ⟶ Y} (hp : c' ≫ p = c') :
    c ≫ conjBy E p = c := by
  unfold conjBy
  rw [← Category.assoc, hc, ← Category.assoc, hp, ← hc, Category.assoc, hE, Category.comp_id]

end Conj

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

/-- **`W Wᵛ ≅ F(P ⊗ Q)`**: the genuine dual read as the opened dual carrier, then the opened tensor comparison. -/
def endIsoL : (carrierData R P hV hp pP).letter ⊗ Chains.BimCat.dualObj (carrierData R P hV hp pP).letter ⟶
    (carrierData R (P.tensor Q) hV hp pPQ).letter :=
  ((carrierData R P hV hp pP).letter ◁ dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU
      pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR) ≫ (carrierTensorIso R P Q hV hp pP pQ pPQ).hom

/-- **`Wᵛ W ≅ F(Q ⊗ P)`.** -/
def endIsoR : Chains.BimCat.dualObj (carrierData R P hV hp pP).letter ⊗ (carrierData R P hV hp pP).letter ⟶
    (carrierData R (Q.tensor P) hV hp pQP).letter :=
  (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ▷
      (carrierData R P hV hp pP).letter) ≫ (carrierTensorIso R Q P hV hp pQ pP pQP).hom

/-- The adjoint of the tensor comparison of opened carriers is its inverse. -/
theorem adj_carrierTensorIso_hom {Z Z' : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
    (A : F.Carrier Z) (B : F.Carrier Z') (pA pB pAB) :
    Chains.BimCat.adj (carrierTensorIso R A B hV hp pA pB pAB).hom = (carrierTensorIso R A B hV hp pA pB pAB).inv :=
  rfl

/-- The identification `W Wᵛ ≅ F(V ⊗ Vᵛ)` is an isometry. -/
theorem endIsoL_iso :
    endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ≫
      Chains.BimCat.adj (endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) = 𝟙 _ := by
  unfold endIsoL
  rw [Chains.BimCat.adj_comp', adj_carrierTensorIso_hom, Chains.BimCat.adj_whiskerLeft_bim, Category.assoc,
    Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    dualCarrierHom_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR, MonoidalCategory.whiskerLeft_id]

/-- The identification `W Wᵛ ≅ F(V ⊗ Vᵛ)` is a coisometry. -/
theorem endIsoL_coiso :
    Chains.BimCat.adj (endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) ≫
      endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR = 𝟙 _ := by
  unfold endIsoL
  rw [Chains.BimCat.adj_comp', adj_carrierTensorIso_hom, Chains.BimCat.adj_whiskerLeft_bim, Category.assoc,
    ← Category.assoc (_ ◁ Chains.BimCat.adj _), ← MonoidalCategory.whiskerLeft_comp,
    dualCarrierHom_coiso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The identification `Wᵛ W ≅ F(Vᵛ ⊗ V)` is an isometry. -/
theorem endIsoR_iso :
    endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ≫
      Chains.BimCat.adj (endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) = 𝟙 _ := by
  unfold endIsoR
  rw [Chains.BimCat.adj_comp', adj_carrierTensorIso_hom, Chains.BimCat.adj_whiskerRight_bim, Category.assoc,
    Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
    dualCarrierHom_iso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR, MonoidalCategory.id_whiskerRight]

/-- The identification `Wᵛ W ≅ F(Vᵛ ⊗ V)` is a coisometry. -/
theorem endIsoR_coiso :
    Chains.BimCat.adj (endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) ≫
      endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR = 𝟙 _ := by
  unfold endIsoR
  rw [Chains.BimCat.adj_comp', adj_carrierTensorIso_hom, Chains.BimCat.adj_whiskerRight_bim, Category.assoc,
    ← Category.assoc (Chains.BimCat.adj _ ▷ _), ← MonoidalCategory.comp_whiskerRight,
    dualCarrierHom_coiso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL
      snakeR, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

include hcapG hcupG in
/-- **The genuine coevaluation goes to the opened cup.** -/
theorem dualCoev_endIsoL :
    (carrierData R P hV hp pP).letter.dualCoev ≫
        endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcup pU pPQ := by
  unfold endIsoL
  rw [← Category.assoc, dualCarrierHom_coev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
    pQP_Q pQ_PQ snakeL snakeR hcapG hcupG]
  unfold carrierCoev
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hcapG hcupG in
/-- **The adjoint of the genuine evaluation goes to the opened adjoint cap.** -/
theorem adjDualEv_endIsoR :
    Chains.BimCat.adj (carrierData R P hV hp pP).letter.dualEv ≫
        endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR =
      (unitCarrierIso R hV hp pU).hom ≫ carrierHom R hV hp hcap.adjoint pU pQP := by
  have hev := dualCarrierHom_ev R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR hcapG hcupG
  have hco := dualCarrierHom_coiso R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
    snakeL snakeR
  rw [← hev, Chains.BimCat.adj_comp', Chains.BimCat.adj_whiskerRight_bim]
  unfold endIsoR carrierEv
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', adj_unitCarrierIso_inv, adj_carrierTensorIso_hom]
  have hF : Chains.BimCat.adj (carrierHom R hV hp hcap pQP pU) = carrierHom R hV hp hcap.adjoint pU pQP :=
    adj_carrierHom R hV hp hcap pQP pU
  rw [hF]
  simp only [Category.assoc]
  rw [← Category.assoc (Chains.BimCat.adj _ ▷ _), ← MonoidalCategory.comp_whiskerRight, hco,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

/-- **The middle cut of `W Wᵛ` goes to the right action on the first factor of `F(P) ⊗ F(Q)`.** -/
theorem endIsoL_mid (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    (unitRight z (carrierData R P hV hp pP).letter ▷ Chains.BimCat.dualObj (carrierData R P hV hp pP).letter) ≫
        endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR =
      endIsoL R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ≫
        ((carrierTensorIso R P Q hV hp pP pQ pPQ).inv ≫
          (unitRight z (carrierData R P hV hp pP).letter ▷ (carrierData R Q hV hp pQ).letter) ≫
          (carrierTensorIso R P Q hV hp pP pQ pPQ).hom) := by
  unfold endIsoL
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]

/-- **The middle cut of `Wᵛ W` goes to the right action on the first factor of `F(Q) ⊗ F(P)`.** -/
theorem endIsoR_mid (z : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ 𝟙_ (BimCat (cornerRefFrobenius hV))) :
    (unitRight z (Chains.BimCat.dualObj (carrierData R P hV hp pP).letter) ▷ (carrierData R P hV hp pP).letter) ≫
        endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR =
      endIsoR R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ≫
        ((carrierTensorIso R Q P hV hp pQ pP pQP).inv ≫
          (unitRight z (carrierData R Q hV hp pQ).letter ▷ (carrierData R P hV hp pP).letter) ≫
          (carrierTensorIso R Q P hV hp pQ pP pQP).hom) := by
  unfold endIsoR
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  conv_rhs => rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  rw [show unitRight z (Chains.BimCat.dualObj (carrierData R P hV hp pP).letter) ≫
      dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR =
      dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ snakeL snakeR ≫
        unitRight z (carrierData R Q hV hp pQ).letter from ract_natural z _]

end Resolution

end SymPlGH.Evaluation.Odd
