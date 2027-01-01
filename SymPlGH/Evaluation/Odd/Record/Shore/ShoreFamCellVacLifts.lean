module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellLifts
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamVacFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairAlphabet
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairRangeTr
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The vacuum lifts of the family at the slots of the cell are the vacuum lifts of the cell (Section 15)

Lemma 15.16 (the lift `X` of `P_B B` for `B` one letter and `P_B` the vacuum
projection), Lemma 15.16 (the anchored realizations), Lemma 15.16 (the vacua of the probes),
Lemma 15.16: at an outer opening
whose last two slots carry the cell `(l₀, r₀)`, the vacuum of the probe of the left shore `inl r₀` and of the mirror
shore `inr l₀` of the family is the vacuum of the probe of the cell on the same side, as a map of bimodules, so the
one-letter vacuum lifts of the two shores are those of the cell.

* `famVacCellPow_homL`, `famVacCellPow_homR`, `famVacCellProj_trL`, `famVacCellProj_trR`: the vacua on the first
  powers of the probes;
* `famVacCellCable_tr`: the cabled passages of the first powers of the two probes through every word;
* `famVacCellRange_tr`, `famVacCellPass_tr`: **the realized range and the realized passages of the word of the two
  vacuum lifts agree with those of the cell**, in the forms of `liftPair_range` and `liftPair_realPass`;
* `famVacCellPairRange_tr`, `famVacCellPairPass_tr`: the same for the range projections and the passages of the
  words of two lifts of any two detector families of lifts, of the family and of the cell, whose lifts at the chosen
  letters are these vacuum lifts.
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

without_info_trees
local notation "Fm" => M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv

without_info_trees
local notation "Act" => pairAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite

without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.Ext

without_info_trees
open scoped Notation.Sides

without_info_trees
set_option hygiene false in
local notation "EReal" => SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (Act) (Fm).toShores.read)



without_info_trees
variable (d : FineCodeData M.X S.charts.right S.charts.left)
without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.FReal

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
set_option hygiene false in
local notation "EDagF" => ReadWords.dagger (ReadWords.extRead (Act) (Fm).toShores.read)
  (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))

without_info_trees
open scoped Notation.CReal

without_info_trees
open scoped Notation.EDagC


without_info_trees
open scoped Notation.hLW

without_info_trees
open scoped Notation.hPL

without_info_trees
open scoped Notation.hPR


without_info_trees
open scoped Notation.hWT


without_info_trees
set_option hygiene false in
local notation "VLF" => famVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

without_info_trees
set_option hygiene false in
local notation "VLC" => cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

without_info_trees
set_option hygiene false in
local notation "VPF" => famVacPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw d c₀

without_info_trees
set_option hygiene false in
local notation "VPC" => cellVacPow M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

without_info_trees
set_option hygiene false in
local notation "TV" => Detectors.Alpha.pw [true, false, true, false] 1

without_info_trees
set_option hygiene false in
local notation "hAPR" => powerReal_eq (Ext) (ExtC) ((Sides) (.inr l₀)) ((ExtC).side true) (hPR) 1

without_info_trees
set_option hygiene false in
local notation "hAPL" => powerReal_eq (Ext) (ExtC) ((Sides) (.inl r₀)) ((ExtC).side false) (hPL) 1

/-- **The vacuum on the first power of the probe of the left shore of the family at the slot `r₀` is that of the left
shore of the cell**, as a map of bimodules. -/
theorem famVacCellPow_homL : ((VPF) (.inl r₀)).hom = ((VPC) false).hom := rfl

/-- **The vacuum on the first power of the probe of the mirror shore of the family at the slot `l₀` is that of the
mirror shore of the cell**, as a map of bimodules. -/
theorem famVacCellPow_homR : ((VPF) (.inr l₀)).hom = ((VPC) true).hom := rfl

/-- The projection of the vacuum lift of the left shore of the family at `r₀` agrees with that of the cell. -/
theorem famVacCellProj_trL : HomTr (hAPL) (hAPL) ((VLF) (.inl r₀)).proj.hom ((VLC) false).proj.hom :=
  HomTr.of_heq _ _ <| heq_of_eq <|
    (congrArg InducedCategory.Hom.hom (famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots hw d c₀ (.inl r₀))).trans
    ((famVacCellPow_homL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
      d).trans (congrArg InducedCategory.Hom.hom (cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)).symm)

/-- The projection of the vacuum lift of the mirror shore of the family at `l₀` agrees with that of the cell. -/
theorem famVacCellProj_trR : HomTr (hAPR) (hAPR) ((VLF) (.inr l₀)).proj.hom ((VLC) true).proj.hom :=
  HomTr.of_heq _ _ <| heq_of_eq <|
    (congrArg InducedCategory.Hom.hom (famVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots hw d c₀ (.inr l₀))).trans
    ((famVacCellPow_homR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
      d).trans (congrArg InducedCategory.Hom.hom (cellVacLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)).symm)

set_option maxHeartbeats 500000 in
/-- **The passages of the first powers of the probes of the two shores of the family at the slots of the cell through
every word agree with those of the cell.** -/
theorem famVacCellCable_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)) ((hWT) T))
      (congrArg₂ (· ⊗ ·) ((hWT) T) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)))
      ((Ext).cablePassage (fun c => (((Sides) (.inr l₀)).powerPassage c 1).tensorLeft
        (((Sides) (.inl r₀)).powerPassage c 1)) T).map.hom
      ((ExtC).cablePassage (fun c => (((ExtC).side true).powerPassage c 1).tensorLeft
        (((ExtC).side false).powerPassage c 1)) T).map.hom :=
  cablePassage_hom_eq (Ext) (ExtC) (hLW) (A₁ := ((Sides) (.inr l₀)).power 1 ⊗ ((Sides) (.inl r₀)).power 1)
    (A₂ := ((ExtC).side true).power 1 ⊗ ((ExtC).side false).power 1) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)) _ _
    (fun c => tensorLeftStep_eqToHom (hAPR) (hAPL) ((hLW) c)
      (powerPassage_hom_eq (Ext) (ExtC) (hLW) _ _ (hPR) (famCellLetter_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀) c 1)
      (powerPassage_hom_eq (Ext) (ExtC) (hLW) _ _ (hPL) (famCellLetter_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀) c 1)) T

/-- The realization of the first power of the mirror probe of the family at `l₀` agrees with that of the cell. -/
theorem famVacCellPowIncl_trR : HomTr (hAPR) ((hWT) (TV))
    (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inr l₀) 1).hom
    (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) true 1).hom :=
  (HomTr.tensor (famCellReal_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw c₀) (HomTr.id rfl)).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) _ [])

/-- The realization of the first power of the left probe of the family at `r₀` agrees with that of the cell. -/
theorem famVacCellPowIncl_trL : HomTr (hAPL) ((hWT) (TV))
    (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inl r₀) 1).hom
    (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 1).hom :=
  (HomTr.tensor (famCellReal_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw c₀) (HomTr.id rfl)).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) _ [])

without_info_trees
set_option hygiene false in
local notation "PIR" => famVacCellPowIncl_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "PIL" => famVacCellPowIncl_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
  l₀ hl₀ r₀ hr₀ hw c₀

without_info_trees
set_option hygiene false in
local notation "PrR" => famVacCellProj_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀ d

without_info_trees
set_option hygiene false in
local notation "PrL" => famVacCellProj_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
  hl₀ r₀ hr₀ hw c₀ d

/-- **The range projection of the realized word of the two vacuum lifts of the family at the slots of the cell agrees
with that of the cell**, in the form of `liftPair_range`. -/
theorem famVacCellRange_tr :
    HomTr ((hWT) (TV ++ TV)) ((hWT) (TV ++ TV))
      (((Ext).appendIso TV TV).hom ≫ (((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 1) ≫ ((VLF) (.inr l₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inr l₀) 1) ⊗ₘ
      ((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inl r₀) 1) ≫ ((VLF) (.inl r₀)).proj ≫
        Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inl r₀) 1)) ≫ ((Ext).appendIso TV TV).inv).hom
      (((ExtC).appendIso TV TV).hom ≫ (((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 1) ≫ ((VLC) true).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) true 1) ⊗ₘ
      ((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 1) ≫ ((VLC) false).proj ≫
        Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 1)) ≫ ((ExtC).appendIso TV TV).inv).hom :=
  (appendHom_hom_tr (Ext) (ExtC) (hLW) TV TV).comp ((HomTr.tensor ((PIR).adj.comp ((PrR).comp (PIR)))
    ((PIL).adj.comp ((PrL).comp (PIL)))).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) TV TV))

/-- **The passage of the realized word of the two vacuum lifts of the family at the slots of the cell through every
word agrees with that of the cell**, in the form of `liftPair_realPass`. -/
theorem famVacCellPass_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWT) (TV ++ TV)) ((hWT) T)) (congrArg₂ (· ⊗ ·) ((hWT) T) ((hWT) (TV ++ TV)))
      (((((Ext).appendIso TV TV).hom ≫ (((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 1) ≫ ((VLF) (.inr l₀)).proj) ⊗ₘ ((EDagF).adjoint (Detectors.Alpha.powIncl
          (fun k => ((FReal) k).toReal) (.inl r₀) 1) ≫ ((VLF) (.inl r₀)).proj))) ▷ (Ext).wordObj T) ≫
      ((Ext).cablePassage (fun c => (((Sides) (.inr l₀)).powerPassage c 1).tensorLeft
        (((Sides) (.inl r₀)).powerPassage c 1)) T).map ≫
      ((Ext).wordObj T ◁ (((((VLF) (.inr l₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 1) ⊗ₘ (((VLF) (.inl r₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
          (.inl r₀) 1)) ≫ ((Ext).appendIso TV TV).inv))).hom
      (((((ExtC).appendIso TV TV).hom ≫ (((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 1) ≫ ((VLC) true).proj) ⊗ₘ ((EDagC).adjoint (Detectors.Alpha.powIncl
          (fun k => ((UReal) k).toReal) false 1) ≫ ((VLC) false).proj))) ▷ (ExtC).wordObj T) ≫
      ((ExtC).cablePassage (fun c => (((ExtC).side true).powerPassage c 1).tensorLeft
        (((ExtC).side false).powerPassage c 1)) T).map ≫
      ((ExtC).wordObj T ◁ (((((VLC) true).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 1) ⊗ₘ (((VLC) false).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 1)) ≫
          ((ExtC).appendIso TV TV).inv))).hom :=
  (HomTr.whiskerRight ((hWT) T) ((appendHom_hom_tr (Ext) (ExtC) (hLW) TV TV).comp
    (HomTr.tensor ((PIR).adj.comp (PrR)) ((PIL).adj.comp (PrL))))).comp
    ((famVacCellCable_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        T).comp (HomTr.whiskerLeft ((hWT) T)
      ((HomTr.tensor ((PrR).comp (PIR)) ((PrL).comp (PIL))).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) TV TV))))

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
local notation "EVW" => ((congrArg (fun l => EReal ((Ext).wordObj l)) (RWF)).trans ((hWT) (TV ++ TV))).trans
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
  (x x' : Ξ') (hx : side' x = .inr l₀) (hx' : side' x' = .inl r₀) (hX : HEq (X' x) ((VLF) (.inr l₀)))
  (hX' : HEq (X' x') ((VLF) (.inl r₀)))
  {Ξ : Type} {side : Ξ → Bool} (X : ∀ z, Detectors.TotalZeroLift ((ExtC).side (side z)))
  (fixC : ∀ z, ((ExtC).side (side z)).unitPow (X z).n ≫ (X z).proj = ((ExtC).side (side z)).unitPow (X z).n)
  (hutC : ∀ a b : Bool, ((ExtC).probeWordPassage ((ExtC).side a) ((UReal) b).toReal.word).Transparent
    (((ExtC).side b).probe.unit ≫ ((UReal) b).toReal.incl))
  (lawC : ∀ z, Detectors.Alpha.AnchorLaw (X z).wordPassage)
  (a b : Ξ) (ha : side a = true) (hb : side b = false) (hXa : HEq (X a) ((VLC) true))
  (hXb : HEq (X b) ((VLC) false))

/-- **The range projection of the realized word of two lifts of a family of lifts of the family agrees with that of
two lifts of a family of lifts of the cell** when the lifts are the vacuum lifts at the slots of the cell
(`famVacCellRange_tr`), along the equal readings of the realization words. -/
theorem famVacCellPairRange_tr :
    HomTr (EVW) (EVW) ((FamF).pairRange x x').hom ((FamC).pairRange a b).hom := by
  have e₁ := HomTr.induced (Detectors.Alpha.liftPair_range_tr (D := Ext) (S := Sides) (side := side')
    (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract) fixF hutF
    lawF x x' hx hx' hX hX')
  have e₃ := HomTr.induced (Detectors.Alpha.liftPair_range_tr (D := ExtC) (S := (ExtC).side) (side := side)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract) fixC hutC
    lawC a b ha hb hXa hXb)
  exact HomTr.trans' (HomTr.trans' e₁ (famVacCellRange_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d)) (HomTr.symm e₃)

/-- **The passage of the realized word of two lifts of a family of lifts of the family through every word agrees with
that of two lifts of a family of lifts of the cell** when the lifts are the vacuum lifts at the slots of the cell
(`famVacCellPass_tr`), along the equal readings of the realization words. -/
theorem famVacCellPairPass_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) (EVW) ((hWT) T)) (congrArg₂ (· ⊗ ·) ((hWT) T) (EVW))
      ((FamF).pairRealPass x x' T).hom ((FamC).pairRealPass a b T).hom := by
  have e₃ := HomTr.induced_list (h := RWF) T (Detectors.Alpha.liftPair_realPass_tr (D := Ext) (S := Sides)
    (side := side') (fun k => ((FReal) k).toReal) (fun k => ((FReal) k).retract) X' (fun k => ((FReal) k).unit_retract)
    fixF hutF lawF x x' T hx hx' hX hX')
  have e₂ := HomTr.induced_list (h := RWC) T (Detectors.Alpha.liftPair_realPass_tr (D := ExtC) (S := (ExtC).side)
    (side := side) (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) X (fun k => ((UReal) k).unit_retract)
    fixC hutC lawC a b T ha hb hXa hXb)
  exact HomTr.trans' (HomTr.trans' e₃ (famVacCellPass_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots l₀ hl₀ r₀ hr₀ hw c₀ d T)) (HomTr.symm e₂)

end Pairs

end SymPlGH.Evaluation.Odd.Record
