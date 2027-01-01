module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLiftPairs
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRangeTr
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The realized words of two lifts of any family agreeing with the total-zero lifts at the slots of the cell

See Section 15. For any family of lifts of the family whose
two named lifts are the total-zero lifts of the family at the slots of the cell, and any family of lifts of the cell
whose two named lifts are its two total-zero lifts, the range of the realized word of the two lifts and its passage
through every word agree along the equal readings of the realization words (`famCellPairRangeG_tr`,
`famCellPairPassG_tr`). The families, the indices and the list `T` stay variables; the lifts enter through equations
of their sides and heterogeneous equalities of the lifts.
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


without_info_trees
open scoped Notation.Fm

without_info_trees
open scoped Notation.Act

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.rlc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)

without_info_trees
open scoped Notation.LIn

without_info_trees
open scoped Notation.RIn

without_info_trees
set_option quotPrecheck false in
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
set_option quotPrecheck false in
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
set_option quotPrecheck false in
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
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.FReal

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "EDagF" => ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

without_info_trees
open scoped Notation.CReal

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.TW

without_info_trees
open scoped Notation.hLW

without_info_trees
open scoped Notation.hPL

without_info_trees
open scoped Notation.hPR

without_info_trees
open scoped Notation.hAPR

without_info_trees
open scoped Notation.hAPL

without_info_trees
open scoped Notation.hWT

without_info_trees
open scoped Notation.PIR

without_info_trees
open scoped Notation.PIL

without_info_trees
open scoped Notation.PrR

without_info_trees
open scoped Notation.PrL

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c₀ : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL ×
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR)
  (d : FineCodeData M.X S.charts.right S.charts.left)

section Pairs


without_info_trees
open scoped Notation.FamF

without_info_trees
open scoped Notation.FamC

without_info_trees
open scoped Notation.RWF

without_info_trees
open scoped Notation.RWC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "EVW" => ((congrArg (fun l => EReal ((Ext).wordObj l)) (RWF)).trans ((hWT) (TW ++ TW))).trans
  (congrArg (fun l => CReal ((ExtC).wordObj l)) (RWC)).symm

without_info_trees
variable {Ξ' : Type} {side' : Ξ' → Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR ⊕
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL}
  (X' : ∀ x, Detectors.TotalZeroLift ((Sides) (side' x)))
  (fixF : ∀ x, ((Sides) (side' x)).unitPow (X' x).n ≫ (X' x).proj = ((Sides) (side' x)).unitPow (X' x).n)
  (hutF : ∀ a b : Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hR ⊕
    Fin (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).hL,
    ((Ext).probeWordPassage ((Sides) a) ((FReal) b).toReal.word).Transparent
      (((Sides) b).probe.unit ≫ ((FReal) b).toReal.incl))
  (lawF : ∀ x, Detectors.Alpha.AnchorLaw (X' x).wordPassage)
  (x x' : Ξ') (hx : side' x = .inr l₀) (hx' : side' x' = .inl r₀) (hX : HEq (X' x) ((Lift) (.inr l₀)))
  (hX' : HEq (X' x') ((Lift) (.inl r₀)))
  {Ξ : Type} {side : Ξ → Bool} (X : ∀ z, Detectors.TotalZeroLift ((ExtC).side (side z)))
  (fixC : ∀ z, ((ExtC).side (side z)).unitPow (X z).n ≫ (X z).proj = ((ExtC).side (side z)).unitPow (X z).n)
  (hutC : ∀ a b : Bool, ((ExtC).probeWordPassage ((ExtC).side a) ((UReal) b).toReal.word).Transparent
    (((ExtC).side b).probe.unit ≫ ((UReal) b).toReal.incl))
  (lawC : ∀ z, Detectors.Alpha.AnchorLaw (X z).wordPassage)
  (a b : Ξ) (ha : side a = true) (hb : side b = false) (hXa : HEq (X a) ((PLift) true))
  (hXb : HEq (X b) ((PLift) false))

set_option maxHeartbeats 210000 in
/-- **The range projection of the realized word of two lifts of a family of lifts of the family agrees with that of
two lifts of a family of lifts of the cell** when the lifts are the total-zero lifts at the slots of the cell
(`famCellRange_tr`), along the equal readings of the realization words. -/
theorem famCellPairRangeG_tr :
    HomTr (EVW) (EVW) ((FamF).pairRange x x').hom ((FamC).pairRange a b).hom := by
  have e₁ := HomTr.induced (Detectors.Alpha.liftPair_range_tr (D := Ext) (S := Sides) (side := side')
    (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract) fixF hutF
    lawF x x' hx hx' hX hX')
  have e₃ := HomTr.induced (Detectors.Alpha.liftPair_range_tr (D := ExtC) (S := (ExtC).side) (side := side)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract) fixC hutC
    lawC a b ha hb hXa hXb)
  exact HomTr.trans' (HomTr.trans' e₁ (famCellRange_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d)) (HomTr.symm e₃)

set_option maxHeartbeats 270000 in
/-- **The passage of the realized word of two lifts of a family of lifts of the family through every word agrees with
that of two lifts of a family of lifts of the cell** when the lifts are the total-zero lifts at the slots of the cell
(`famCellPass_tr`), along the equal readings of the realization words. -/
theorem famCellPairPassG_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) (EVW) ((hWT) T)) (congrArg₂ (· ⊗ ·) ((hWT) T) (EVW))
      ((FamF).pairRealPass x x' T).hom ((FamC).pairRealPass a b T).hom := by
  have e₃ := HomTr.induced_list (h := RWF) T (Detectors.Alpha.liftPair_realPass_tr (D := Ext) (S := Sides)
    (side := side') (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract)
    fixF hutF lawF x x' T hx hx' hX hX')
  have e₂ := HomTr.induced_list (h := RWC) T (Detectors.Alpha.liftPair_realPass_tr (D := ExtC) (S := (ExtC).side)
    (side := side) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract)
    fixC hutC lawC a b T ha hb hXa hXb)
  exact HomTr.trans' (HomTr.trans' e₃ (famCellPass_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d T)) (HomTr.symm e₂)

end Pairs

end SymPlGH.Evaluation.Odd.Record
