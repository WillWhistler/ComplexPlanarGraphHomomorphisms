module

public import SymPlGH.Evaluation.Odd.Structure.ShoreTwistHost
public import SymPlGH.Evaluation.Odd.Structure.ShoreSideSquares

/-!
# The chain of a shore under the slot action Lemmas 13.27 and 15.17

Lemmas 13.27 and 15.17.

For a slot permutation `g`, a slot `i` of a shore and its image `i' = g(i)`, on a full corner (`V Vᴴ = 1`), with the
data of the shore at `i` and `i'`:

* `ShoreSide.twistWireSeed`: the opened seed of the wire is fixed by the slot action;
* `ShoreSide.twistSeedData`, `twistN`, `twistRW`, `twistLamW`, `twistRightData`, `twistWireSplit`: the seed data, the
  neutral algebra with its actions on the wire, the right-action data and the splitting `W = Np ⊗_A M` of the shore
  at `i` and `i'`, as data of twisted correspondences;
* `ShoreSide.twistChain`, `twistMate`: **the chain `R : P W → W P` and its genuine mate at `i` and `i'` as maps of
  twisted correspondences**; `twistChainPassage`, `twistMatePassage`: the same as unitary passages, whose components
  are the chain and mate passages of the shores at `i` and `i'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat EndAlgebra EndAlgebra.FrobeniusProbe

namespace ShoreSide

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {F : CodeFamily σ'} {e : Bool → σ'} {pt : ∀ b, F.X (e b)}
  {q : ℕ}

variable (σ : ShoreSide F e pt q) (O : OuterOpening F) {r : ℕ}
  {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount O.sort)) (i i' : Fin (O.n + 2))
  (hgi : slotPerm O.sort g i = i')
  (pD : CPass O.res V σ.D) (pA : CPass O.res V σ.A) (pW : CPass O.res V σ.W) (pWv : CPass O.res V σ.Wv)
  (pN : CPass O.res V σ.N)

/-- The inclusion of the cut wire at `i` and `i'`. -/
abbrev twistCutι : σ.twistCutW O hV hp h_vv g i i' hgi pW ⟶ twistCarrier O.res hV hp h_vv g σ.W pW :=
  Twisted.cutι (twistCarrier O.res hV hp h_vv g σ.W pW) (σ.pos O hV i) (σ.pos O hV i')
    (σ.pos_central O hV i) (σ.pos_central O hV i') (σ.twistPos_eq O hV h_vv g i i' hgi) (σ.pos_idem O hV i)
    (σ.pos_idem O hV i') (σ.pos_star O hV i) (σ.pos_star O hV i')

/-- **The opened seed of the wire is fixed by the slot action** (Lemma 15.17). -/
abbrev twistWireSeed :
    𝟙_ (Twisted (cornerRefFrobenius hV) (cornerSlotAut O.res hV h_vv g)) ⟶ twistCarrier O.res hV hp h_vv g σ.W pW :=
  Twisted.seed (twistCarrier O.res hV hp h_vv g σ.W pW) ((carrierData O.res σ.W hV hp pW).seedVec σ.w)
    ((carrierData O.res σ.W hV hp pW).seedVec σ.w)
    (OpenedCarrierData.seedVec_central (O.wire_passesLiterally σ.W hV hp pW σ.w_literal))
    (OpenedCarrierData.seedVec_central (O.wire_passesLiterally σ.W hV hp pW σ.w_literal))
    (carrierTwist_seedVec O.res hV hp h_vv g σ.W pW σ.w)

/-- **The seed data of the shore at `i` and `i'`** (Lemma 15.17). -/
abbrev twistSeedData (hi : O.sort i = e σ.s) : (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).SeedData :=
  SeedData.ofPositions (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).p (σ.twistCutι O hV hp h_vv g i i' hgi pW)
    (Twisted.Hom.ext
      (BimCat.cutι_iso (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i))
      (BimCat.cutι_iso (σ.pos O hV i') (σ.pos_central O hV i') (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i') (σ.pos_star O hV i')))
    (Twisted.Hom.ext
      (BimCat.cutι_range (σ.pos O hV i) (σ.pos_central O hV i) (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i) (σ.pos_star O hV i))
      (BimCat.cutι_range (σ.pos O hV i') (σ.pos_central O hV i') (carrierData O.res σ.W hV hp pW).letter
        (σ.pos_idem O hV i') (σ.pos_star O hV i')))
    (σ.twistWireSeed O hV hp h_vv g pW)
    (Twisted.Hom.ext (σ.shoreSeed_iso O hV hp pW) (σ.shoreSeed_iso O hV hp pW))
    (Twisted.Hom.ext (σ.shore_fixed O hV hp i pD pA pW pWv hi)
      (σ.shore_fixed O hV hp i' pD pA pW pWv (σ.twist_sort O g i i' hgi hi)))
    ((σ.twistShoreHost O hV hp h_vv g i i' hgi pD pA pW pWv hi).probe_DF_supp _ _ _ _ _ _)

/-- **The neutral algebra `N = F(N)` under the slot action.** -/
abbrev twistN :
    FrobeniusAlgebra (Twisted.monoidalDagger (F := cornerRefFrobenius hV) (a := cornerSlotAut O.res hV h_vv g)) :=
  twistCarrierLetterAlg O.res hV hp h_vv g σ.N σ.N_magic σ.N_rowUnit (hom_onesCol σ.N σ.N_rowUnit) pN
    (passesCarrier_tensor O.res hV hp _ _ pN pN) (passesCarrier_unitC O.res hV hp)

/-- The right action of `N` on the wire under the slot action. -/
abbrev twistRW :
    twistCarrier O.res hV hp h_vv g σ.W pW ⊗ (σ.twistN O hV hp h_vv g pN).obj ⟶ twistCarrier O.res hV hp h_vv g σ.W pW :=
  twistCarrierTensor O.res hV hp h_vv g σ.W σ.N pW pN (passesCarrier_tensor O.res hV hp _ _ pW pN) ≫
    twistCarrierHom O.res hV hp h_vv g σ.rightAct_hom (passesCarrier_tensor O.res hV hp _ _ pW pN) pW

/-- The left action of `N` on the wire under the slot action. -/
abbrev twistLamW :
    (σ.twistN O hV hp h_vv g pN).obj ⊗ twistCarrier O.res hV hp h_vv g σ.W pW ⟶ twistCarrier O.res hV hp h_vv g σ.W pW :=
  twistCarrierTensor O.res hV hp h_vv g σ.N σ.W pN pW (passesCarrier_tensor O.res hV hp _ _ pN pW) ≫
    twistCarrierHom O.res hV hp h_vv g σ.leftAct_hom (passesCarrier_tensor O.res hV hp _ _ pN pW) pW

/-- The cut right action of `N` on `M = pW` at `i` and `i'`. -/
abbrev twistR :
    σ.twistCutW O hV hp h_vv g i i' hgi pW ⊗ (σ.twistN O hV hp h_vv g pN).obj ⟶
      σ.twistCutW O hV hp h_vv g i i' hgi pW :=
  cutAct (d := Twisted.monoidalDagger) (σ.twistCutι O hV hp h_vv g i i' hgi pW) (σ.twistRW O hV hp h_vv g pW pN)

variable (hi : O.sort i = e σ.s) (hcpi₁ : σ.HcPi O hV hp i pD pA pW pWv pN hi)
  (hcpi₂ : σ.HcPi O hV hp i' pD pA pW pWv pN (σ.twist_sort O g i i' hgi hi))

/-- **The right-action data of the shore at `i` and `i'`** (Lemma 15.17). -/
abbrev twistRightData : (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).RightActionData :=
  (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).rightOfDagger (σ.twistN O hV hp h_vv g pN)
    (σ.twistR O hV hp h_vv g i i' hgi pW pN)
    (Twisted.Hom.ext (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).r_assoc
      (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).r_assoc)
    (Twisted.Hom.ext (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).r_unit
      (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).r_unit)
    (Twisted.Hom.ext (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).r_dagger
      (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).r_dagger)
    σ.shoreCR
    (Twisted.Hom.ext (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).coiso
      (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).coiso)
    (Twisted.Hom.ext hcpi₁ hcpi₂)

/-- **The splitting `W = Np ⊗_A M` of the wire at `i` and `i'`** (Lemma 15.17). -/
abbrev twistWireSplit :
    twistCarrier O.res hV hp h_vv g σ.W pW ⟶
      (σ.twistN O hV hp h_vv g pN).obj ⊗ σ.twistCutW O hV hp h_vv g i i' hgi pW :=
  σ.shoreCW • Twisted.monoidalDagger.adjoint (MoritaWire.act (σ.twistN O hV hp h_vv g pN)
    (σ.twistLamW O hV hp h_vv g pW pN) (σ.twistCutι O hV hp h_vv g i i' hgi pW))

/-- **The chain `R : P W → W P` of the shore at `i` and `i'`** (Lemma 15.17). -/
abbrev twistChain :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ twistCarrier O.res hV hp h_vv g σ.W pW ⟶
      twistCarrier O.res hV hp h_vv g σ.W pW ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  chainMap (σ.twistSeedData O hV hp h_vv g i i' hgi pD pA pW pWv hi)
    (σ.twistRightData O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂)
    (σ.twistWireSplit O hV hp h_vv g i i' hgi pW pN)

/-- The first component of the twisted chain is the chain map of the shore at `i`. -/
theorem twistChain_fst :
    (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).fst =
      chainMap (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).seedData
        (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).rightData
        (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).wireSplit :=
  rfl

/-- The second component of the twisted chain is the chain map of the shore at `i'`. -/
theorem twistChain_snd :
    (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).snd =
      chainMap (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).seedData
        (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).rightData
        (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).wireSplit :=
  rfl

/-- **The genuine mate of the chain at `i` and `i'`** (Lemma 15.17), across the cup and cap of the genuine dual. -/
abbrev twistMate :
    (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P ⊗ Twisted.dual (twistCarrier O.res hV hp h_vv g σ.W pW) ⟶
      Twisted.dual (twistCarrier O.res hV hp h_vv g σ.W pW) ⊗ (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P :=
  wireMate (d := Twisted.monoidalDagger)
    (Twisted.monoidalDagger.adjoint (Twisted.dualEv (twistCarrier O.res hV hp h_vv g σ.W pW)))
    (Twisted.monoidalDagger.adjoint (Twisted.dualCoev (twistCarrier O.res hV hp h_vv g σ.W pW)))
    (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂)

/-- The first component of the twisted mate is the wire mate of the shore at `i`. -/
theorem twistMate_fst :
    (σ.twistMate O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).fst =
      wireMate (d := BimCat.bimMonoidalDagger)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualEv)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualCoev)
        (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).fst :=
  rfl

/-- The second component of the twisted mate is the wire mate of the shore at `i'`. -/
theorem twistMate_snd :
    (σ.twistMate O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).snd =
      wireMate (d := BimCat.bimMonoidalDagger)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualEv)
        (BimCat.bimMonoidalDagger.adjoint (carrierData O.res σ.W hV hp pW).letter.dualCoev)
        (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).snd :=
  rfl

variable (Q₁ : ShoreSquares (σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁))
  (Q₂ : ShoreSquares (σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂))

/-- **The chain passage of the shore at `i` and `i'`** as a unitary passage of twisted correspondences: its
components are the chain passages of the shores at `i` and `i'`. -/
def twistChainPassage :
    Passage Twisted.monoidalDagger (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P
      (twistCarrier O.res hV hp h_vv g σ.W pW) :=
  Twisted.passageOf ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).toShoreData Q₁).chainPassage
    ((σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).toShoreData Q₂).chainPassage
    (by
      have h := (σ.twistChain O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).comm
      rw [σ.twistChain_fst O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂,
        σ.twistChain_snd O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂] at h
      exact h)

/-- **The mate passage of the shore at `i` and `i'`** as a unitary passage of twisted correspondences. -/
def twistMatePassage :
    Passage Twisted.monoidalDagger (σ.twistProbe O hV hp h_vv g i i' hgi pD pA pW pWv hi).P
      (Twisted.dual (twistCarrier O.res hV hp h_vv g σ.W pW)) :=
  Twisted.passageOf ((σ.shorePkgs O hV hp i pD pA pW pWv pN hi hcpi₁).toShoreData Q₁).matePassage
    ((σ.shorePkgs O hV hp i' pD pA pW pWv pN _ hcpi₂).toShoreData Q₂).matePassage
    (by
      have h := (σ.twistMate O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂).comm
      rw [σ.twistMate_fst O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂,
        σ.twistMate_snd O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂,
        σ.twistChain_fst O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂,
        σ.twistChain_snd O hV hp h_vv g i i' hgi pD pA pW pWv pN hi hcpi₁ hcpi₂] at h
      exact h)

end ShoreSide

end SymPlGH.Evaluation.Odd
