module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreFamCellRange
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDLift
public import SymPlGH.Evaluation.Odd.Chains.WordsCableTransport
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The lifts of the family at the slots of the cell are the lifts of the cell (Section 15)

Lemma 15.16 (the lift of `P_B B` is the range of the projection that `P_B` induces on the corresponding word in `P`; the
anchored realizations): at an outer opening whose last two slots carry the cell `(l₀, r₀)`, the shores of the family at
the slots of the cell (the left shore `inl r₀`, the mirror shore `inr l₀`) are the shores of the cell, so their probes
pass the letters `W`, `Wᵛ` as the probes of the cell, and the projections of their total-zero lifts on the squares of
the probes are the total-zero pairs of the cell, as maps of bimodules.

* `famCellChain_homL`, `famCellMate_homL`, `famCellChain_homR`, `famCellMate_homR`: the passages of the probes
  through the letters;
* `famCellProj_homL`, `famCellProj_homR`: the projections of the total-zero lifts;
* `famCellLetter_trL`, `famCellLetter_trR`, `famCellReal_trL`, `famCellReal_trR`, `famCellProj_trL`,
  `famCellProj_trR`, `famCellCable_tr`: the same as maps agreeing along the equal readings (`HomTr`), and the cabled
  passages of the squares of the two probes through every word;
* `famCellRange_tr`, `famCellPass_tr`: **the realized range and the realized passages of the word of the two lifts
  agree with those of the cell**, in the forms of `liftPair_range` and `liftPair_realPass`.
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
open scoped Notation.rlc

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
open scoped Notation.LIn

without_info_trees
open scoped Notation.RIn

without_info_trees
variable (d : FineCodeData M.X S.charts.right S.charts.left)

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

/-- The chain of the left shore of the family at the slot `r₀` is the chain of the left shore of the cell. -/
theorem famCellChain_homL :
    (((Sides) (.inl r₀)).letterPassage false).map.hom = (((ExtC).side false).letterPassage false).map.hom :=
  (famChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀).trans
    ((cellChain_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm.trans
      (passageInl_letters_hom _).symm)

/-- The genuine mate of the chain of the left shore of the family at the slot `r₀` is that of the cell. -/
theorem famCellMate_homL :
    (((Sides) (.inl r₀)).letterPassage true).map.hom = (((ExtC).side false).letterPassage true).map.hom :=
  (famMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ r₀).trans
    ((cellMate_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm.trans
      (passageInl_letters_hom _).symm)

set_option maxHeartbeats 1250000 in
/-- **The projection of the total-zero lift of the left shore of the family at the slot `r₀` is the total-zero pair
of the left shore of the cell** on the square of the probe. -/
theorem famCellProj_homL : ((Lift) (.inl r₀)).proj.hom = ((PLift) false).proj.hom := by
  have hproj : ((Lift) (.inl r₀)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  have hm := MapL r₀ (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inl r₀))
  have hc := cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw false
  have e1 := congrArg (fun f => f.hom) (hproj.trans hm)
  have e2 := congrArg (fun f => f.hom) hc
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact congrArg (fun f => f.hom) (ReadWords.Shores.inlHom_pairPower
    (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores (.inl r₀) _).symm

/-- The chain of the mirror shore of the family at the slot `l₀` is the chain of the mirror shore of the cell. -/
theorem famCellChain_homR :
    (((Sides) (.inr l₀)).letterPassage false).map.hom = (((ExtC).side true).letterPassage false).map.hom :=
  (famChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀).trans
    ((cellChainR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).symm.trans
      (passageInl_letters_hom _).symm)

/-- The genuine mate of the chain of the mirror shore of the family at the slot `l₀` is that of the cell. -/
theorem famCellMate_homR :
    (((Sides) (.inr l₀)).letterPassage true).map.hom = (((ExtC).side true).letterPassage true).map.hom :=
  (famMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots hw c₀ l₀).trans
    ((cellMateR_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).symm.trans
      (passageInl_letters_hom _).symm)

set_option maxHeartbeats 1350000 in
/-- **The projection of the total-zero lift of the mirror shore of the family at the slot `l₀` is the total-zero pair
of the mirror shore of the cell** on the square of the probe. -/
theorem famCellProj_homR : ((Lift) (.inr l₀)).proj.hom = ((PLift) true).proj.hom := by
  have hproj : ((Lift) (.inr l₀)).proj = _ := Detectors.ProbeCoordinates.lift_proj _ _ _ _ _ _
  have hm := MapR l₀ (M.famPDD_natural d O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (.inr l₀))
  have hc := cellPDDLift_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw true
  have e1 := congrArg (fun f => f.hom) (hproj.trans hm)
  have e2 := congrArg (fun f => f.hom) hc
  refine e1.trans (Eq.trans ?_ e2.symm)
  exact congrArg (fun f => f.hom) (ReadWords.Shores.inlHom_pairPower
    (M.pairFam O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv).toShores (.inr l₀) _).symm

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
open scoped Notation.TW

/-- The letters `W`, `Wᵛ` of the family and of the cell have equal readings. -/
theorem famCellLetter_real : ∀ b, EReal ((Ext).letter b) = CReal ((ExtC).letter b)
  | false => rfl
  | true => rfl

/-- The probe of the left shore of the family at the slot `r₀` has the reading of the left probe of the cell. -/
theorem famCellProbe_realL : EReal ((Sides) (.inl r₀)).probe.obj = CReal ((ExtC).side false).probe.obj := rfl

/-- The probe of the mirror shore of the family at the slot `l₀` has the reading of the mirror probe of the cell. -/
theorem famCellProbe_realR : EReal ((Sides) (.inr l₀)).probe.obj = CReal ((ExtC).side true).probe.obj := rfl

without_info_trees
open scoped Notation.hLW

without_info_trees
open scoped Notation.hPL

without_info_trees
open scoped Notation.hPR

/-- The passages of the left probe of the family at `r₀` through the letters agree with those of the cell. -/
theorem famCellLetter_trL (b : Bool) :
    (((Sides) (.inl r₀)).letterPassage b).map.hom = eqToHom (congrArg₂ (· ⊗ ·) (hPL) ((hLW) b)) ≫
      (((ExtC).side false).letterPassage b).map.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) ((hLW) b) (hPL)).symm := by
  cases b
  · exact HomTr.of_heq (congrArg₂ (· ⊗ ·) (hPL) ((hLW) false)) (congrArg₂ (· ⊗ ·) ((hLW) false) (hPL))
      (heq_of_eq (famCellChain_homL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw c₀))
  · exact HomTr.of_heq (congrArg₂ (· ⊗ ·) (hPL) ((hLW) true)) (congrArg₂ (· ⊗ ·) ((hLW) true) (hPL))
      (heq_of_eq (famCellMate_homL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw c₀))

/-- The passages of the mirror probe of the family at `l₀` through the letters agree with those of the cell. -/
theorem famCellLetter_trR (b : Bool) :
    (((Sides) (.inr l₀)).letterPassage b).map.hom = eqToHom (congrArg₂ (· ⊗ ·) (hPR) ((hLW) b)) ≫
      (((ExtC).side true).letterPassage b).map.hom ≫ eqToHom (congrArg₂ (· ⊗ ·) ((hLW) b) (hPR)).symm := by
  cases b
  · exact HomTr.of_heq (congrArg₂ (· ⊗ ·) (hPR) ((hLW) false)) (congrArg₂ (· ⊗ ·) ((hLW) false) (hPR))
      (heq_of_eq (famCellChain_homR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw c₀))
  · exact HomTr.of_heq (congrArg₂ (· ⊗ ·) (hPR) ((hLW) true)) (congrArg₂ (· ⊗ ·) ((hLW) true) (hPR))
      (heq_of_eq (famCellMate_homR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
          hr₀ hw c₀))

without_info_trees
open scoped Notation.hAPR

without_info_trees
open scoped Notation.hAPL

without_info_trees
open scoped Notation.hWT

set_option maxHeartbeats 940000 in
/-- **The passages of the squares of the probes of the two shores of the family at the slots of the cell through every
word agree with those of the cell.** -/
theorem famCellCable_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)) ((hWT) T))
      (congrArg₂ (· ⊗ ·) ((hWT) T) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)))
      ((Ext).cablePassage (fun c => (((Sides) (.inr l₀)).powerPassage c 2).tensorLeft
        (((Sides) (.inl r₀)).powerPassage c 2)) T).map.hom
      ((ExtC).cablePassage (fun c => (((ExtC).side true).powerPassage c 2).tensorLeft
        (((ExtC).side false).powerPassage c 2)) T).map.hom :=
  cablePassage_hom_eq (Ext) (ExtC) (hLW) (A₁ := ((Sides) (.inr l₀)).power 2 ⊗ ((Sides) (.inl r₀)).power 2)
    (A₂ := ((ExtC).side true).power 2 ⊗ ((ExtC).side false).power 2) (congrArg₂ (· ⊗ ·) (hAPR) (hAPL)) _ _
    (fun c => tensorLeftStep_eqToHom (hAPR) (hAPL) ((hLW) c)
      (powerPassage_hom_eq (Ext) (ExtC) (hLW) _ _ (hPR) (famCellLetter_trR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀) c 2)
      (powerPassage_hom_eq (Ext) (ExtC) (hLW) _ _ (hPL) (famCellLetter_trL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
          pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀) c 2)) T

/-- The realization of the left probe of the family at `r₀` agrees with that of the cell. -/
theorem famCellReal_trL : HomTr (hPL) ((hWT) [true, false, true, false])
    ((FReal) (.inl r₀)).toReal.incl.hom ((UReal) false).toReal.incl.hom :=
  HomTr.of_heq _ _ HEq.rfl

/-- The realization of the mirror probe of the family at `l₀` agrees with that of the cell. -/
theorem famCellReal_trR : HomTr (hPR) ((hWT) [true, false, true, false])
    ((FReal) (.inr l₀)).toReal.incl.hom ((UReal) true).toReal.incl.hom :=
  HomTr.of_heq _ _ HEq.rfl

/-- The realization of the square of a probe from that of the probe agrees along the equal readings. -/
theorem powIncl_two_tr {A₁ : ReadWords.Words (ReadWords.extRead (Act) (Fm).toShores.read)}
    {A₂ : ReadWords.Words (ReadWords.extRead (actc) (Shc).read)} (hA : EReal A₁ = CReal A₂)
    {ι₁ : A₁ ⟶ (Ext).wordObj [true, false, true, false]} {ι₂ : A₂ ⟶ (ExtC).wordObj [true, false, true, false]}
    (hι : HomTr hA ((hWT) [true, false, true, false]) ι₁.hom ι₂.hom) :
    HomTr (congrArg₂ (· ⊗ ·) hA (congrArg₂ (· ⊗ ·) hA (rfl : 𝟙_ (BimCat (cornerRefFrobenius hV)) = 𝟙_ _)))
      ((hWT) (Detectors.Alpha.pw [true, false, true, false] 2))
      (((ι₁ ⊗ₘ ((ι₁ ⊗ₘ 𝟙 _) ≫ ((Ext).appendIso _ []).inv)) ≫ ((Ext).appendIso _ _).inv).hom)
      (((ι₂ ⊗ₘ ((ι₂ ⊗ₘ 𝟙 _) ≫ ((ExtC).appendIso _ []).inv)) ≫ ((ExtC).appendIso _ _).inv).hom) :=
  (HomTr.tensor hι ((HomTr.tensor hι (HomTr.id rfl)).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) _ []))).comp
    (appendInv_hom_tr (Ext) (ExtC) (hLW) _ _)

/-- The projection of the lift of the left shore of the family at `r₀` agrees with the total-zero pair of the cell. -/
theorem famCellProj_trL : HomTr (hAPL) (hAPL) ((Lift) (.inl r₀)).proj.hom ((PLift) false).proj.hom :=
  HomTr.of_heq _ _ <| heq_of_eq <| famCellProj_homL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw c₀ d

/-- The projection of the lift of the mirror shore of the family at `l₀` agrees with the total-zero pair of the
cell. -/
theorem famCellProj_trR : HomTr (hAPR) (hAPR) ((Lift) (.inr l₀)).proj.hom ((PLift) true).proj.hom :=
  HomTr.of_heq _ _ <| heq_of_eq <| famCellProj_homR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw c₀ d

without_info_trees
open scoped Notation.PIR

without_info_trees
open scoped Notation.PIL

without_info_trees
open scoped Notation.PrR

without_info_trees
open scoped Notation.PrL

/-- **The range projection of the realized word of the two lifts of the family at the slots of the cell agrees with
that of the cell**, in the form of `liftPair_range`. -/
theorem famCellRange_tr :
    HomTr ((hWT) (TW ++ TW)) ((hWT) (TW ++ TW))
      (((Ext).appendIso TW TW).hom ≫ (((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 2) ≫ ((Lift) (.inr l₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inr l₀) 2) ⊗ₘ
      ((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inl r₀) 2) ≫ ((Lift) (.inl r₀)).proj ≫
        Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal) (.inl r₀) 2)) ≫ ((Ext).appendIso TW TW).inv).hom
      (((ExtC).appendIso TW TW).hom ≫ (((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 2) ≫ ((PLift) true).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) true 2) ⊗ₘ
      ((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 2) ≫ ((PLift) false).proj ≫
        Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 2)) ≫ ((ExtC).appendIso TW TW).inv).hom :=
  (appendHom_hom_tr (Ext) (ExtC) (hLW) TW TW).comp ((HomTr.tensor ((PIR).adj.comp ((PrR).comp (PIR)))
    ((PIL).adj.comp ((PrL).comp (PIL)))).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) TW TW))

set_option maxHeartbeats 430000 in
/-- **The passage of the realized word of the two lifts of the family at the slots of the cell through every word
agrees with that of the cell**, in the form of `liftPair_realPass`. -/
theorem famCellPass_tr (T : List Bool) :
    HomTr (congrArg₂ (· ⊗ ·) ((hWT) (TW ++ TW)) ((hWT) T)) (congrArg₂ (· ⊗ ·) ((hWT) T) ((hWT) (TW ++ TW)))
      (((((Ext).appendIso TW TW).hom ≫ (((EDagF).adjoint (Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 2) ≫ ((Lift) (.inr l₀)).proj) ⊗ₘ ((EDagF).adjoint (Detectors.Alpha.powIncl
          (fun k => ((FReal) k).toReal) (.inl r₀) 2) ≫ ((Lift) (.inl r₀)).proj))) ▷ (Ext).wordObj T) ≫
      ((Ext).cablePassage (fun c => (((Sides) (.inr l₀)).powerPassage c 2).tensorLeft
        (((Sides) (.inl r₀)).powerPassage c 2)) T).map ≫
      ((Ext).wordObj T ◁ (((((Lift) (.inr l₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
        (.inr l₀) 2) ⊗ₘ (((Lift) (.inl r₀)).proj ≫ Detectors.Alpha.powIncl (fun k => ((FReal) k).toReal)
          (.inl r₀) 2)) ≫ ((Ext).appendIso TW TW).inv))).hom
      (((((ExtC).appendIso TW TW).hom ≫ (((EDagC).adjoint (Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 2) ≫ ((PLift) true).proj) ⊗ₘ ((EDagC).adjoint (Detectors.Alpha.powIncl
          (fun k => ((UReal) k).toReal) false 2) ≫ ((PLift) false).proj))) ▷ (ExtC).wordObj T) ≫
      ((ExtC).cablePassage (fun c => (((ExtC).side true).powerPassage c 2).tensorLeft
        (((ExtC).side false).powerPassage c 2)) T).map ≫
      ((ExtC).wordObj T ◁ (((((PLift) true).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal)
        true 2) ⊗ₘ (((PLift) false).proj ≫ Detectors.Alpha.powIncl (fun k => ((UReal) k).toReal) false 2)) ≫
          ((ExtC).appendIso TW TW).inv))).hom :=
  (HomTr.whiskerRight ((hWT) T) ((appendHom_hom_tr (Ext) (ExtC) (hLW) TW TW).comp
    (HomTr.tensor ((PIR).adj.comp (PrR)) ((PIL).adj.comp (PrL))))).comp
    ((famCellCable_tr M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw c₀
        T).comp (HomTr.whiskerLeft ((hWT) T)
      ((HomTr.tensor ((PrR).comp (PIR)) ((PrL).comp (PIL))).comp (appendInv_hom_tr (Ext) (ExtC) (hLW) TW TW))))

end SymPlGH.Evaluation.Odd.Record
