module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamLiftTwist
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The slot action at the lifts of the mirror shores of the family (Lemmas 13.27 and 15.16)

Lemma 13.27, Lemma 15.16 (the mirror shore read on the wire along the source identification): a slot permutation `g`
carrying the slot of the mirror shore at `l` to that at `l'` carries the probe of the shore, its chain read on the wire
and the mate of this chain, its realized unit and its total-zero lift to those at `l'`.

On the chain datum of a cell `c₀` with the projection letters, at a full corner (`V Vᴴ = 1`), for mirror shores `l`,
`l'` with `g (slot l) = slot l'`, at shore indices `k`, `k'` equal to them:

* `famProbeTwistR`: the twisted unitary of the descended probes (`ShoreSide.twistProbe`);
* `famLettersTwistR`: the chains read on the wire along the source identification and their genuine mates are
  intertwined (`twistChainTHom`, `twistMateTHom`);
* `famRealTwistR`: the realized units are intertwined (`ShoreSide.sideRealize_twist` along the source
  identification, `pairWords_twist`);
* `famProjTwistR`: the projections of the total-zero lifts are intertwined: the descents of the cuts of the opened
  conjugate total-zero pair;
* `famLiftTwistR`: **the slot action at the lifts of the mirror shores at `l` and `l'`** (`LiftTwist`).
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
  (l l' : Fin (M.outerFamily.slotCount O.sort false))
  (hgl : slotPerm O.sort g (M.outerFamily.slotAt O.sort false l) = M.outerFamily.slotAt O.sort false l')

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
local notation "MapR" => Detectors.famCoordinates_map_inr (Fm) (Act)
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
open scoped Notation.sl

without_info_trees
open scoped Notation.sl'

without_info_trees
open scoped Notation.TwR

without_info_trees
open scoped Notation.TwCutι

without_info_trees
open scoped Notation.srcTw

/-- **The twisted unitary of the descended probes of the mirror shores at `l` and `l'`** under `g`, at shore indices
equal to them. -/
def famProbeTwistR (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l) (hk' : k' = .inr l') :
    BimCat.TwistIso (cornerSlotAut O.res hV h_vv g) ((EReal) ((Sides) k).probe.obj)
      ((EReal) ((Sides) k').probe.obj) := by
  subst hk hk'
  exact (TwR).P.u

without_info_trees
open scoped Notation.PTR

/-- **The chains read on the wire and their genuine mates at the mirror shores `l` and `l'`are intertwined**
(Lemmas 15.16 and 13.27) by the twisted unitaries of the probes and of the letters. -/
theorem famLettersTwistR (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l) (hk' : k' = .inr l') :
    ∀ b, BimCat.TwistIso.Intertwines (((PTR) k k' hk hk').tensor ((uL) b)) (((uL) b).tensor ((PTR) k k' hk hk'))
      (((Sides) k).letterPassage b).map.hom (((Sides) k').letterPassage b).map.hom := by
  subst hk hk'
  exact Bool.forall_bool.2
    ⟨BimCat.mat_comm_of_eq
      (famChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (famChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l')
      (M.rightSide.twistChainTHom O hV hp h_vv g (sl) (sl') hgl pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (M.shore_hcpiR O hV hp (sl) pDR pAL pR1 pRv pAR _)
        (M.shore_hcpiR O hV hp (sl') pDR pAL pR1 pRv pAR _) (srcTw)).comm,
    BimCat.mat_comm_of_eq
      (famMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l)
      (famMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l')
      (M.rightSide.twistMateTHom O hV hp h_vv g (sl) (sl') hgl pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l) (M.shore_hcpiR O hV hp (sl) pDR pAL pR1 pRv pAR _)
        (M.shore_hcpiR O hV hp (sl') pDR pAL pR1 pRv pAR _) (srcTw)).comm⟩

/-- **The realized units of the probes of the mirror shores at `l` and `l'` are intertwined** (Lemmas 15.16 and 13.27):
the realizations of the descended probes in `(Wᵛ W)(Wᵛ W)` along the source identification
(`ShoreSide.sideRealize_twist`), read in the word `Wᵛ W Wᵛ W` (`pairWords_twist`). -/
theorem famRealTwistR (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l) (hk' : k' = .inr l') :
    BimCat.TwistIso.Intertwines ((PTR) k k' hk hk') (BimCat.wordTwist (Ext) (Ext) (uL) [true, false, true, false])
      ((FReal) k).incl.hom ((FReal) k').incl.hom := by
  subst hk hk'
  exact BimCat.TwistIso.Intertwines.comp
    (BimCat.TwistIso.Intertwines.comp (BimCat.Twisted.Hom.comm (𝟙 (TwR).P))
      (BimCat.TwistIso.Intertwines.comp
        (M.rightSide.sideRealize_twist O hV hp h_vv g (sl) (sl') hgl pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false l) (srcTw) pAR
          (M.shore_hcpiR O hV hp (sl) pDR pAL pR1 pRv pAR _) (M.shore_hcpiR O hV hp (sl') pDR pAL pR1 pRv pAR _))
        (BimCat.Twisted.Hom.comm ((𝟙 (BimCat.Twisted.dual (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
            𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
          (𝟙 (BimCat.Twisted.dual (twistCarrier O.res hV hp h_vv g M.L1 pL1)) ⊗ₘ
            𝟙 (twistCarrier O.res hV hp h_vv g M.L1 pL1))))))
    (BimCat.pairWords_twist (Ext) (uL))

without_info_trees
set_option hygiene false in
local notation "CutPairT" => ((TwCutι) ⊗ₘ (TwCutι)) ≫
  twistTensorOpened O.res hV hp h_vv g (M.rightPDD d).hom pDR pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) pDR
    pDR (passesCarrier_tensor O.res hV hp _ _ pDR pDR) ≫
  (BimCat.Twisted.Hom.adj (TwCutι) ⊗ₘ BimCat.Twisted.Hom.adj (TwCutι))

set_option maxHeartbeats 300000 in
/-- **The projections of the total-zero lifts of the mirror shores at `l` and `l'` are intertwined** (Lemma 15.16,
Lemma 13.27): the descents of the cuts of the opened conjugate total-zero pair at `l` and `l'`. -/
theorem famProjTwistR (k k' : Fin (Fm).hR ⊕ Fin (Fm).hL) (hk : k = .inr l) (hk' : k' = .inr l') :
    BimCat.TwistIso.Intertwines (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTR) k k' hk hk') 2)
      (BimCat.powTwist (Ext) (s₁ := (Sides) k) (s₂ := (Sides) k') ((PTR) k k' hk hk') 2)
      ((Lift) k).proj.hom ((Lift) k').proj.hom := by
  subst hk hk'
  have h₁ : ((Lift) (.inr l)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  have h₂ : ((Lift) (.inr l')).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  exact BimCat.mat_comm_of_eq
    (congrArg InducedCategory.Hom.hom
      (h₁.trans (MapR l (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l)))))
    (congrArg InducedCategory.Hom.hom
      (h₂.trans (MapR l' (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l')))))
    (((TwR).P ◁ (ρ_ (TwR).P).hom) ≫ (TwR).descend₂ ((TwR).letters₂ (CutPairT)) ≫
      ((TwR).P ◁ (ρ_ (TwR).P).inv)).comm

/-- **The slot action at the lifts of the mirror shores at `l` and `l'`** (Lemmas 13.27 and 15.16), at lifts `x`,
`x'` of these shores. -/
def famLiftTwistR (x x' : Lex (Fin (Fm).hR ⊕ Fin (Fm).hL)) (hx : ofLex x = .inr l) (hx' : ofLex x' = .inr l') :
    BimCat.LiftTwist (Ext) (uL) (FReal) 2 (ofLex x) (ofLex x') ((Lift) (ofLex x)).incl ((Lift) (ofLex x')).incl where
  uP := (PTR) (ofLex x) (ofLex x') hx hx'
  letters := famLettersTwistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g l l'
    hgl (ofLex x) (ofLex x') hx hx'
  real := famRealTwistR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g l l' hgl
    (ofLex x) (ofLex x') hx hx'
  proj := famProjTwistR M xfer d O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw h_vv c₀ g l l'
    hgl (ofLex x) (ofLex x') hx hx'

end SymPlGH.Evaluation.Odd.Record
