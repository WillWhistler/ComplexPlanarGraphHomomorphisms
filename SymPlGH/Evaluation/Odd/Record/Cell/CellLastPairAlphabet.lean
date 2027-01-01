module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairVacua
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Shore.Notation

/-!
# The realized units of the two probes at the cell of the last pair of slots (Section 15)

Lemma 15.16 (the unit, embedded by the left action in the chart, goes to the coevaluation with the unit inserted in
the middle, and every full chain passes it literally; the lift and its passages), Lemma 15.17 (the realization of a
lift at a pair of slots).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the members opened by the slots before
them, on the chains of the cell with the projection letters (`cellExt`):

* `cellLeftReal_actual`, `cellRightReal_actual`: the realizations of the two probes are supported actual maps;
* `cellUnitReal`: **the realized units of the two probes at the cell**, the left probe (`false`) cut by the position
  `z^R_{r₀}` and the mirror probe (`true`) along the source identification cut by `z^L_{l₀}`, in the word `Wᵛ W Wᵛ W`;
* `cellHut`: the realized units are passed literally by the word passages of both probes (the hypothesis `hut` of the
  lift detectors);
* `cellLastAlphabet`, `cellLastFamily`: the realized alphabet of the wires, the two probes and the two vacuum lifts of
  the cell, and the detector family of the two lifts under the anchor rule of Lemma 15.16 for the vacuum lifts
  (`vacLaw`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker


without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped RNatCell.Notation.Core

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.LIn

without_info_trees
open scoped Notation.RIn

without_info_trees
open scoped RNatCell.Notation.JB

without_info_trees
open scoped RNatCell.Notation.Dat

without_info_trees
open scoped RNatCell.Notation.ChAct

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Lifts_cellJ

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

/-! ### The realized units of the two probes at the cell -/

without_info_trees
variable (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

/-- **The realization of the left probe at the cell is a supported actual map** (Lemma 15.16), in
the words of the cell. -/
theorem cellLeftReal_actual :
    (InducedCategory.homMk (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)) :
      @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P false))
        (.tensor (.tensor (.letter .Wd) (.letter .W)) (.tensor (.letter .Wd) (.letter .W)))) ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    ((LIn).sideRealize_actual (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _) (RangeActual.id _)
      ((LIn).conjCut.congr (by exact congrArg BimCat.conjHom (Category.comp_id _).symm))
      (JB).rangeActual_unitAR (JB).scalarClosed_qScale)

/-- **The realization of the mirror probe at the cell is a supported actual map** (Section 15), along the source
identification of its wire with the wire, in the words of the cell. -/
theorem cellRightReal_actual :
    (InducedCategory.homMk (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
        (M.srcWire O hV hp pR1 pL1)) :
      @Quiver.Hom (ReadWords.Words (Pre).toShores.read) _ (.letter (.P true))
        (.tensor (.tensor (.letter .Wd) (.letter .W)) (.tensor (.letter .Wd) (.letter .W)))) ∈ (ChAct).actual :=
  mem_rangeLetterAct_of_transport _
    ((RIn).sideRealize_actual
      (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _) (M.srcWire O hV hp pR1 pL1) (JB).rangeActual_srcWire
      ((JB).rangeActual_conjCarryR hw (M.outerFamily.slotAt O.sort true r₀) (M.outerFamily.sort_slotAt true r₀)
        (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)
        (M.outerFamily.slotAt O.sort false l₀) (M.outerFamily.sort_slotAt false l₀)
        (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀))
      (JB).rangeActual_unitAL (JB).scalarClosed_qScale)

set_option maxHeartbeats 1700000 in
/-- **The realized unit of the left probe at the cell** (for Lemma 15.17), on the chains of the cell with the projection
letters: the realization of the probe in the word `Wᵛ W Wᵛ W`, the unit going to a nonzero multiple of the nested cup
cut by the position `z^R_{r₀}`, of Gram `q |S|`. -/
def cellLeftReal :
    (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).UnitRealization
      ((cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side false) :=
  ChainData.UnitRealization.ofPairInl (D₁ := Dat) _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _)) ((Dat).side false)
    (InducedCategory.homMk (M.leftSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
      (M.outerFamily.sort_slotAt true r₀) (M.shore_hcpi O hV hp _ pDL pAR pL1 pLv pAL _) (𝟙 _)))
    (cellLeftReal_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (by
      ext
      exact M.leftSide.sideRealize_iso O hV hp _ pDL pAR pL1 pLv pAL _ _ (𝟙 _) (adj_id_iso _))
    ((Pre).toShores.hmU (M.toPair.rightPosS O hV r₀)) _ M.leftSide.side_unit_ne
    (by
      ext
      exact M.leftSide.side_unit O hV hp _ pDL pAR pL1 pLv pAL _ _ (𝟙 _) (adj_id_iso _) (adj_id_coiso _))
    _ (card_scale_ne M M.leftSide)
    (by
      ext
      exact M.leftSide.side_gram' O hV hp _ pL1 (M.outerFamily.sort_slotAt true r₀) (𝟙 _) (adj_id_iso _)
        (adj_id_coiso _))

set_option maxHeartbeats 1700000 in
/-- **The realized unit of the mirror probe at the cell** (for Lemma 15.17), on the chains of the
cell with the projection
letters: the realization of the probe in the word `Wᵛ W Wᵛ W` along the source identification of its wire with the
wire, the unit going to a nonzero multiple of the nested cup cut by the position `z^L_{l₀}`, of Gram `q |T|`. -/
def cellRightReal :
    (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).UnitRealization
      ((cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side true) :=
  ChainData.UnitRealization.ofPairInl (D₁ := Dat) _ (fun f hf => ReadWords.extAct_inl _ _ _ _ _ f hf)
    (ReadWords.extAct_finite _ _ _ _ _ (Fine.frameAct_finite O.res hV hp _ _ _)) ((Dat).side true)
    (InducedCategory.homMk (M.rightSide.sideRealize O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
      (M.outerFamily.sort_slotAt false l₀) (M.shore_hcpiR O hV hp _ pDR pAL pR1 pRv pAR _)
      (M.srcWire O hV hp pR1 pL1)))
    (cellRightReal_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (by
      ext
      exact M.rightSide.sideRealize_iso O hV hp _ pDR pAL pR1 pRv pAR _ _ (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1))
    ((Pre).toShores.hmU (M.toPair.leftPosS O hV l₀)) _ M.rightSide.side_unit_ne
    (by
      ext
      exact M.rightSide.side_unit O hV hp _ pDR pAL pR1 pRv pAR _ _ (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1))
    _ (card_scale_ne M M.rightSide)
    (by
      ext
      exact M.rightSide.side_gram' O hV hp _ pR1 (M.outerFamily.sort_slotAt false l₀) (M.srcWire O hV hp pR1 pL1)
        (M.srcWire_iso O hV hp pR1 pL1) (M.srcWire_coiso O hV hp pR1 pL1))

/-- **The realized units of the two probes at the cell** (for Lemma 15.17): the left probe (`false`)
and the mirror probe
(`true`). -/
def cellUnitReal : ∀ b,
    (cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).UnitRealization
      ((cellExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw).side b)
  | false => cellLeftReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  | true => cellRightReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw

/-- The cut of each realized unit at the cell acts equally on both sides of the probe of each side: the positions of
the cell commute with both probes. -/
theorem cellUnitReal_commutes : ∀ a b : Bool,
    UnitCommutes ((UReal) b).pos ((ExtC).side a).probe.obj
  | false, false => ReadWords.unitCommutes_inl ((Core).P_positions.2 cellIdx₀)
  | true, false => ReadWords.unitCommutes_inl ((Core).Q_positions.2 cellIdx₀)
  | false, true => ReadWords.unitCommutes_inl ((Core).P_positions.1 cellIdx₀)
  | true, true => ReadWords.unitCommutes_inl ((Core).Q_positions.1 cellIdx₀)

/-- **The realized units of the two probes at the cell are passed literally by the word passages of both probes**
(Lemma 15.16: every full chain passes this unit literally; the hypothesis `hut`
of the lift detectors). -/
theorem cellHut (a b : Bool) :
    ((ExtC).probeWordPassage ((ExtC).side a) ((UReal) b).toReal.word).Transparent
      (((ExtC).side b).probe.unit ≫ ((UReal) b).toReal.incl) :=
  ((UReal) b).unit_transparent ((ExtC).side a) (ChainData.FamilyLaws.mate (D := ExtC) (S := (ExtC).side) a)
    (cellUnitReal_commutes M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw a b)

/-! ### The realized alphabet of the vacuum lifts at the cell -/

set_option backward.isDefEq.respectTransparency.types false in
/-- **The realized alphabet of the vacuum lifts at the cell** (Lemma 15.16): the wires `W`, `Wᵛ`, the two
probes realized by their units in `Wᵛ W Wᵛ W`, and the one-letter vacuum lifts of the two probes. -/
noncomputable abbrev cellLastAlphabet :=
  Detectors.Alpha.liftAlphabet (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
    (cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

without_info_trees
variable (vacLaw : ∀ x, Detectors.Alpha.AnchorLaw
  ((cellVacLift M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    x).wordPassage))

set_option backward.isDefEq.respectTransparency.types false in
/-- **The detector family of the two vacuum lifts at the cell** (Lemma 15.16), under the anchor rule of
Lemma 15.16 for the vacuum lifts. -/
noncomputable abbrev cellLastFamily :=
  Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((UReal) k).toReal)
    (fun k => ((UReal) k).retract) (Lifts) (fun k => ((UReal) k).unit_retract)
    (cellLastLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) vacLaw

end SymPlGH.Evaluation.Odd.Record
