module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwist
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The slot action at the lifts of the left shores of the family (Lemmas 13.27 and 15.16)

Lemma 13.27, Lemma 15.16: a slot permutation `g`
carrying the slot of the left shore at `j` to that at `j'` carries the probe of the shore, its chain and the mate of
its chain, its realized unit and its total-zero lift to those at `j'`.

On the chain datum of a cell `c₀` with the projection letters, at a full corner (`V Vᴴ = 1`), for left shores `j`,
`j'` with `g (slot j) = slot j'`, at shore indices `k`, `k'` equal to them:

* `famProbeTwistL`: the twisted unitary of the descended probes (`ShoreSide.twistProbe`);
* `famLettersTwistL`: the chains and their genuine mates are intertwined (`twistChainPassage`, `twistMatePassage`);
* `famRealTwistL`: the realized units are intertwined (`ShoreSide.sideRealize_twist`, `pairWords_twist`);
* `famProjTwistL`: the projections of the total-zero lifts are intertwined: the descents of the cuts of the opened
  total-zero pair (`twistCutDι`, `twistTensorOpened`);
* `famLiftTwistL`: **the slot action at the lifts of the left shores at `j` and `j'`** (`LiftTwist`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr) (d : FineCodeData M.X S.charts.right S.charts.left)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1)
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (g : SlotPerm (S.outer.slotCount O.sort))
  (j j' : Fin (M.outerFamily.slotCount O.sort true))
  (hgj : slotPerm O.sort g (M.outerFamily.slotAt O.sort true j) = M.outerFamily.slotAt O.sort true j')

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

without_info_trees
open scoped Notation.FReal

without_info_trees
set_option hygiene false in
local notation "Lift" => M.famLift d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (famHb M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀)

without_info_trees
set_option hygiene false in
local notation "MapL" => Detectors.famCoordinates_map_inl (Fm) (Act)
  (famRangeM M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famSeed_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw (Prod.snd c₀))
  (famZL_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (famZR_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (fam_shore_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw)
  (pairAct_finite M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots) c₀
  (M.famPairCode d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv)

without_info_trees
open scoped Notation.uL

without_info_trees
open scoped Notation.sj

without_info_trees
open scoped Notation.sj'

without_info_trees
open scoped Notation.TwL_3

without_info_trees
open scoped Notation.TwCutι_2

/-- **The twisted unitary of the descended probes of the left shores at `j` and `j'`** under `g`, at shore indices
equal to them. -/
def famProbeTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.TwistIso (cornerSlotAut O.res hV h_vv g) ((EReal) ((Sides) k).probe.obj)
      ((EReal) ((Sides) k').probe.obj) := by
  subst hk hk'
  exact (TwL).P.u

without_info_trees
open scoped Notation.PTL

/-- **The chains and their genuine mates at the left shores `j` and `j'` are intertwined** (Lemmas 15.16 and 13.27) by
the twisted unitaries of the probes and of the letters. -/
theorem famLettersTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    ∀ b, BimCat.TwistIso.Intertwines (((PTL) k k' hk hk').tensor ((uL) b)) (((uL) b).tensor ((PTL) k k' hk hk'))
      (((Sides) k).letterPassage b).map.hom (((Sides) k').letterPassage b).map.hom := by
  subst hk hk'
  exact Bool.forall_bool.2
    ⟨BimCat.mat_comm_of_eq
      (famChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (famChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j')
      (M.leftSide.twistChainPassage O hV hp h_vv g (sj) (sj') hgj pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true j) (M.shore_hcpi O hV hp (sj) pDL pAR pL1 pLv pAL _)
        (M.shore_hcpi O hV hp (sj') pDL pAR pL1 pLv pAL _)
        (M.shoreSquaresL O hV hp (sj) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
        (M.shoreSquaresL O hV hp (sj') pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j'))).map.comm,
    BimCat.mat_comm_of_eq
      (famMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j)
      (famMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ j')
      (M.leftSide.twistMatePassage O hV hp h_vv g (sj) (sj') hgj pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true j) (M.shore_hcpi O hV hp (sj) pDL pAR pL1 pLv pAL _)
        (M.shore_hcpi O hV hp (sj') pDL pAR pL1 pLv pAL _)
        (M.shoreSquaresL O hV hp (sj) pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j))
        (M.shoreSquaresL O hV hp (sj') pDL pAR pL1 pLv pAL (M.outerFamily.sort_slotAt true j'))).map.comm⟩

/-- **The realized units of the probes of the left shores at `j` and `j'` are intertwined** (Lemmas 15.16 and 13.27):
the realizations of the descended probes in `(Wᵛ W)(Wᵛ W)` (`ShoreSide.sideRealize_twist`), read in the word
`Wᵛ W Wᵛ W` (`pairWords_twist`). -/
theorem famRealTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.TwistIso.Intertwines ((PTL) k k' hk hk') (BimCat.wordTwist (Ext) (Ext) (uL) [true, false, true, false])
      ((FReal) k).incl.hom ((FReal) k').incl.hom := by
  subst hk hk'
  exact BimCat.TwistIso.Intertwines.comp
    (BimCat.TwistIso.Intertwines.comp (BimCat.Twisted.Hom.comm (𝟙 (TwL).P))
      (BimCat.TwistIso.Intertwines.comp
        (M.leftSide.sideRealize_twist O hV hp h_vv g (sj) (sj') hgj pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true j) (𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1)) pAL
          (M.shore_hcpi O hV hp (sj) pDL pAR pL1 pLv pAL _) (M.shore_hcpi O hV hp (sj') pDL pAR pL1 pLv pAL _))
        (BimCat.Twisted.Hom.comm ((𝟙 (BimCat.Twisted.dual (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
            𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
          (𝟙 (BimCat.Twisted.dual (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
            𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1))))))
    (BimCat.pairWords_twist (Ext) (uL))

without_info_trees
set_option hygiene false in
local notation "CutPairT" => ((TwCutι) ⊗ₘ (TwCutι)) ≫
  twistTensorOpened O.res hV hp h_vv g (M.leftPDD d).hom pDL pDL (passesCarrier_tensor O.res hV hp _ _ pDL pDL) pDL pDL
    (passesCarrier_tensor O.res hV hp _ _ pDL pDL) ≫
  (BimCat.Twisted.Hom.adj (TwCutι) ⊗ₘ BimCat.Twisted.Hom.adj (TwCutι))

set_option maxHeartbeats 300000 in
/-- **The projections of the total-zero lifts of the left shores at `j` and `j'` are intertwined** (Lemma 15.16,
Lemma 13.27): the descents of the cuts of the opened total-zero pair at `j` and `j'`. -/
theorem famProjTwistL (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inl j) (hk' : k' = .inl j') :
    BimCat.TwistIso.Intertwines (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTL) k k' hk hk') 2)
      (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTL) k k' hk hk') 2)
      ((Lift) k).proj.hom ((Lift) k').proj.hom := by
  subst hk hk'
  have h₁ : ((Lift) (.inl j)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  have h₂ : ((Lift) (.inl j')).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  exact BimCat.mat_comm_of_eq
    (congrArg InducedCategory.Hom.hom
      (h₁.trans (MapL j (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j)))))
    (congrArg InducedCategory.Hom.hom
      (h₂.trans (MapL j' (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl j')))))
    (((TwL).P ◁ (ρ_ (TwL).P).hom) ≫ (TwL).descend₂ ((TwL).letters₂ (CutPairT)) ≫
      ((TwL).P ◁ (ρ_ (TwL).P).inv)).comm

/-- **The slot action at the lifts of the left shores at `j` and `j'`** (Lemmas 13.27 and 15.16), at lifts `x`,
`x'` of these shores. -/
def famLiftTwistL (x x' : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inl j) (hx' : ofLex x' = .inl j') :
    BimCat.LiftTwist (Ext) (uL) (FReal) 2 (ofLex x) (ofLex x') ((Lift) (ofLex x)).incl ((Lift) (ofLex x')).incl where
  uP := (PTL) (ofLex x) (ofLex x') hx hx'
  letters := famLettersTwistL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j'
    hgj (ofLex x) (ofLex x') hx hx'
  real := famRealTwistL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j' hgj
    (ofLex x) (ofLex x') hx hx'
  proj := famProjTwistL M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g j j'
    hgj (ofLex x) (ofLex x') hx hx'

end SymPlGH.Evaluation.Odd.Record
