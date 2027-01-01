module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadC
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacSelf
public import SymPlGH.Evaluation.Odd.Chains.ChainPad
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The joint crossing at the cell descends through the pads of the matching cut (Section 15)

Lemma 15.16 (the joint crossing `C : P Q → Q P`, natural through `W`), Lemma 15.16 (the Morita
factor `χ`, the seed gauge `u`, the chain `R` through
`W = Np ⊗_A M`; the padding), Lemma 15.17 (both sides intertwine the passage through `eW`).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, with the pad `S = eW` of the matching cut:

* `BimCat.cutIncl_comp_cutι`: the inclusion of a smaller cut wire, followed by the larger one, is the smaller one;
* `cellShoreChain_pad_false`, `cellShoreChain_pad_true`: **the chain of each shore on its pad** `pW` is its corner
  passage (`ShoreData.whiskerLeft_chain_of_coact`, through the source identification for the mirror shore);
* `cellChain_pad_false`, `cellChain_pad_true`, `cellChain_pad`: **the chain of each shore on the pad of the matching
  cut** is the Morita factor restricted to the pad, after the adjoint seed gauge; `cellPad_descends_of_natural`: a
  crossing of two probes natural for their chains descends through the pads;
* `cellCross_natural`: the joint crossing, read in the bimodules, is natural for the cabled chains of the two shores;
* `cellCross_descent`: **the joint crossing descends through the pads**: its compression by the two seed gauges,
  tensored with the pad, is carried by the cabled restricted Morita factors to the joint crossing on the pad;
* `cellGauge_corner_false`, `cellGauge_corner_true`, `cellCross_cut`: the seed gauges read on the corners through the
  corner inclusions, and the cut of the compressed joint crossing is the cut of the compressed opened mixed exchange
  `F(τ)` (Lemma 15.16);
* `cellCross_descent_twist`: **the joint crossing descends through the pads to the compression of `F(τ)`** by the
  corner isometries `k` of the two shores (`cellPos_commD`, `cellPos_pad`: the pad absorbs the matching cut);
* `cellPadChi_unitary`, `cellCross_padLeft`: the restricted Morita factors are unitary, and the two-letter left padding
  changes carry the joint crossing to the compressed `F(τ)`; `cellTwist_range`: the compressed `F(τ)` keeps the ranges
  of the corner isometries.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {z z' : K} (hz : ∀ a, z * a = a * z) (hz' : ∀ a, z' * a = a * z') {W W' : BimCat F}
  (hidem : z * z = z) (hidem' : z' * z' = z') (hstar : star z = z) (hstar' : star z' = z')

/-- **The inclusion of the smaller cut wire, followed by the larger cut wire, is the smaller cut wire**
(`z ≤ z'`, `u` a coisometry). -/
theorem cutIncl_comp_cutι (hle : z * z' = z) {u : W' ⟶ W} (hu' : adj u ≫ u = 𝟙 W) :
    cutIncl hz hz' hidem hidem' hstar hstar' u ≫ cutι z' hz' W' hidem' hstar' ≫ u = cutι z hz W hidem hstar := by
  unfold cutIncl
  simp only [Category.assoc]
  rw [← Category.assoc (adj (cutι z' hz' W' hidem' hstar')), cutι_range, ← Category.assoc (adj u),
    ← unitLeft_natural, Category.assoc, hu', Category.comp_id, ← unitLeft_natural,
    unitLeft_cutObj_of_le hz hz' W hidem hstar hle, Category.id_comp]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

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
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped Notation.Pre Notation.actc Notation.ExtC Notation.Wc_cellJ

set_option hygiene false in
local notation "WR" => (carrierData O.res M.R1 hV hp pR1).letter

open scoped Notation.PRC Notation.LetM RNatCell.Notation.IM Notation.CrossE RNatCell.Notation.XC_2 RNatCell.Notation.SDc
  Notation.cutE

set_option hygiene false in
local notation "jL" => BimCat.cutι (M.leftSide.pos O hV (M.outerFamily.slotAt O.sort true r₀))
  (M.leftSide.pos_central O hV (M.outerFamily.slotAt O.sort true r₀)) Wc
  (M.leftSide.pos_idem O hV (M.outerFamily.slotAt O.sort true r₀))
  (M.leftSide.pos_star O hV (M.outerFamily.slotAt O.sort true r₀))

set_option hygiene false in
local notation "jR" => BimCat.cutι (M.rightSide.pos O hV (M.outerFamily.slotAt O.sort false l₀))
  (M.rightSide.pos_central O hV (M.outerFamily.slotAt O.sort false l₀)) WR
  (M.rightSide.pos_idem O hV (M.outerFamily.slotAt O.sort false l₀))
  (M.rightSide.pos_star O hV (M.outerFamily.slotAt O.sort false l₀)) ≫ M.srcWire O hV hp pR1 pL1

/-! ### The pads of the shores and of the matching cut -/

/-- The pad of the matching cut inside the pad of the left shore, followed by the inclusion of that pad into the
wire, is the inclusion of the pad of the matching cut. -/
theorem cellPadIM_cut_false : IM false ≫ jL = cutE := by
  have h := BimCat.cutIncl_comp_cutι (M.cellPos_central O hV (l₀, r₀))
    (M.leftSide.pos_central O hV (M.outerFamily.slotAt O.sort true r₀)) (M.cellPos_mul_self O hV (l₀, r₀))
    (M.leftSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.leftSide.pos_star O hV _)
    (cellPos_le_left M O hV l₀ r₀) (cellW_adj_id M O hV hp pL1)
  rw [Category.comp_id] at h
  exact h

/-- The pad of the matching cut inside the pad of the mirror shore, followed by the inclusion of that pad into the
mirror wire and the source identification, is the inclusion of the pad of the matching cut. -/
theorem cellPadIM_cut_true : IM true ≫ jR = cutE :=
  BimCat.cutIncl_comp_cutι (M.cellPos_central O hV (l₀, r₀))
    (M.rightSide.pos_central O hV (M.outerFamily.slotAt O.sort false l₀)) (M.cellPos_mul_self O hV (l₀, r₀))
    (M.rightSide.pos_idem O hV _) (M.cellPos_star O hV (l₀, r₀)) (M.rightSide.pos_star O hV _)
    (cellPos_le_right M O hV l₀ r₀) (M.srcWire_coiso O hV hp pR1 pL1)

/-! ### The chains on the pads -/

/-- **The chain of the left shore on its pad is its corner passage** (Lemma 15.16). -/
theorem cellShoreChain_pad_false :
    ((SDc false).probe.obj ◁ jL) ≫ (SDc false).chainPassage.map =
      (SDc false).G.cornerPass ≫ (jL ▷ (SDc false).probe.obj) :=
  ShoreData.whiskerLeft_chain_of_coact (SDc false) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).cut_wireSplit

/-- **The chain of the mirror shore on its pad is its corner passage**, through the source identification
(Lemma 15.16). -/
theorem cellShoreChain_pad_true :
    ((SDc true).probe.obj ◁ jR) ≫ (SDc true).chainPassage.map =
      (SDc true).G.cornerPass ≫ (jR ▷ (SDc true).probe.obj) :=
  BimCat.shoreDataT_whiskerLeft_chain (cellPkgsR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀)
    (cellSquaresR M O hV hp pAR pAL pR1 pRv pDR l₀ r₀) (M.toPair.srcWire O hV hp pR1 pL1)
    (M.toPair.srcWire_iso O hV hp pR1 pL1) (M.toPair.srcWire_coiso O hV hp pR1 pL1)
    (M.toPair.shoreSeedR_srcWire O hV hp pR1 pL1) (cellPkgsL M O hV hp pDL pAR pL1 pLv pAL l₀ r₀).hseed

/-- **The chain of the left shore on the pad of the matching cut** (Lemmas 15.16 and 15.17): the Morita
factor restricted to the pad `S = eW`, after the adjoint seed gauge. -/
theorem cellChain_pad_false :
    ((SDc false).probe.obj ◁ cutE) ≫ (SDc false).chainPassage.map =
      ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (SDc false).G.gauge ▷ PRC (LetM)) ≫
        Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false) ≫
        (cutE ▷ (SDc false).probe.obj) := by
  have h := whiskerLeft_comp_pad (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (i := IM false)
    (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (ReadWords.Shores.extPadJoint_commL (R := O.res) (hV := hV) (act₀ := actc) (m' := Sum.inr (LetM))
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false))
    (cellShoreChain_pad_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
    (cellPadIM_cut_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀) rfl
  exact h

/-- **The chain of the mirror shore on the pad of the matching cut** (Lemmas 15.16 and 15.17). -/
theorem cellChain_pad_true :
    ((SDc true).probe.obj ◁ cutE) ≫ (SDc true).chainPassage.map =
      ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (SDc true).G.gauge ▷ PRC (LetM)) ≫
        Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true) ≫
        (cutE ▷ (SDc true).probe.obj) := by
  have h := whiskerLeft_comp_pad (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) (i := IM true)
    (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (ReadWords.Shores.extPadJoint_commL (R := O.res) (hV := hV) (act₀ := actc) (m' := Sum.inr (LetM))
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true))
    (cellShoreChain_pad_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀)
    (cellPadIM_cut_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀) rfl
  exact h

/-- **The chain of each shore on the pad of the matching cut** (Lemmas 15.16 and 15.17). -/
theorem cellChain_pad (b : Bool) :
    ((SDc b).probe.obj ◁ cutE) ≫ (SDc b).chainPassage.map =
      ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (SDc b).G.gauge ▷ PRC (LetM)) ≫
        Detectors.restrictChi BimCat.bimMonoidalDagger (SDc b).X.chiL (IM b) ≫ (cutE ▷ (SDc b).probe.obj) := by
  cases b
  · exact cellChain_pad_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
  · exact cellChain_pad_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀

/-! ### The joint crossing on the pad -/

/-- **The joint crossing, read in the bimodules, is natural for the cabled chains of the two shores** (Lemma 15.16). -/
theorem cellCross_natural :
    Detectors.ObjNatural ((SDc false).chainPassage.tensorLeft (SDc true).chainPassage)
      ((SDc true).chainPassage.tensorLeft (SDc false).chainPassage) (CrossE).hom := by
  have h := congrArg InducedCategory.Hom.hom (XC).jointCrossing.natural_W
  have eR : (ExtC).R.map.hom = (SDc false).chainPassage.map :=
    cellExtSide_toW_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have eS : (ExtC).S.map.hom = (SDc true).chainPassage.map :=
    cellExtSide_toW_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  simp only [InducedCategory.comp_hom, ReadWords.whiskerRight_hom, ReadWords.whiskerLeft_hom, Passage.tensorLeft,
    ReadWords.associator_hom_hom, ReadWords.associator_inv_hom, eR, eS] at h
  unfold Detectors.ObjNatural
  simp only [Passage.tensorLeft]
  exact h

/-- **The joint crossing descends through the pads of the matching cut** (Lemmas 15.16 and 15.17: both sides
intertwine the passage through `eW`): its compression by the seed gauges of the two shores, tensored with the
pad `S = eW`, is carried by the cabled restricted Morita factors to the joint crossing on the pad. -/
theorem cellCross_descent :
    ((((SDc false).G.gauge ⊗ₘ (SDc true).G.gauge) ≫ (CrossE).hom ≫
        ((BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (SDc true).G.gauge ⊗ₘ
          (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint (SDc false).G.gauge)) ▷ PRC (LetM)) ≫
      padPair (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
        (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false)) =
    padPair (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
        (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true)) ≫
      (PRC (LetM) ◁ (CrossE).hom) :=
  descent_of_natural (SDc false).chainPassage (SDc true).chainPassage (ReadWords.projJ_iso (LetM))
    (SDc false).G.gauge_isometry (SDc true).G.gauge_isometry
    (cellChain_pad_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellChain_pad_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellCross_natural M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

/-! ### The joint crossing on the pad through the opened mixed exchange -/

open scoped RNatCell.Notation.ePos RNatCell.Notation.adjB_kL_etc

/-- The position of the cell is idempotent. -/
theorem cellPos_idem' : ePos ≫ ePos = ePos :=
  SymPlGH.Evaluation.Odd.Record.cellPosC_idem ..

/-- The position of the cell is self-adjoint. -/
theorem cellPos_adjoint' : adjB (ePos) = ePos := by
  rw [cellCutE_eq M O hV l₀ r₀]; exact cellCutE_adjoint M O hV l₀ r₀

/-- **The seed gauge of the left shore on the corner** (Lemma 15.16). -/
theorem cellGauge_corner_false :
    (SDc false).G.gauge ≫ adjB (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) =
      unitLeft (ePos) (SDc false).X.DF.obj ≫ kL ≫
        adjB (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j :=
  (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).seedData.gauge_adjoint_probeFineIncl
    (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).htr
      (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).hca (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).hc)
    (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)

/-- **The seed gauge of the mirror shore on the corner** (Lemma 15.16). -/
theorem cellGauge_corner_true :
    (SDc true).G.gauge ≫ adjB (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) =
      unitLeft (ePos) (SDc true).X.DF.obj ≫ kR ≫
        adjB (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j :=
  (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).seedData.gauge_adjoint_probeFineIncl
    (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).htr
      (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).hca (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).hc)
    (M.cellSplitDRight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv (l₀, r₀) hVe hpe hVz)

/-- **The cut of the compressed joint crossing is the cut of the opened mixed exchange** (Lemma 15.16: the `e`-corner of
the joint crossing is `e F(τ)`): cut by the matching cut on both sides, the compression of the joint crossing by the
seed gauges is the compression of the opened mixed exchange `F(τ)` by the corner isometries `k` of the two shores. -/
theorem cellCross_cut :
    (unitLeft (ePos) (SDc false).X.DF.obj ⊗ₘ unitLeft (ePos) (SDc true).X.DF.obj) ≫
        (((SDc false).G.gauge ⊗ₘ (SDc true).G.gauge) ≫ (CrossE).hom ≫
          (adjB (SDc true).G.gauge ⊗ₘ adjB (SDc false).G.gauge)) ≫
        (unitLeft (ePos) (SDc true).X.DF.obj ⊗ₘ unitLeft (ePos) (SDc false).X.DF.obj) =
      (unitLeft (ePos) (SDc false).X.DF.obj ⊗ₘ unitLeft (ePos) (SDc true).X.DF.obj) ≫
        ((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ≫
        (unitLeft (ePos) (SDc true).X.DF.obj ⊗ₘ unitLeft (ePos) (SDc false).X.DF.obj) :=
  corner_cut_eq (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (s₁ := (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j)
    (s₂ := (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j)
    (cellPos_idem' M O hV l₀ r₀) (cellPos_adjoint' M O hV l₀ r₀) (XC).crossing_corner
    (cellGauge_corner_false M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellGauge_corner_true M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ hVe hpe hVz)
    (cellIncA_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)
    (cellIncB_range M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz)

/-- The position of the cell commutes with the detector. -/
theorem cellPos_commD (b : Bool) : UnitCommutes (ePos) (SDc b).X.DF.obj := by
  rw [cellCutE_eq M O hV l₀ r₀]; exact cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ b

/-- The position of the cell fixes the pad. -/
theorem cellPos_pad : unitLeft (ePos) (PRC (LetM)) = 𝟙 _ := by
  rw [cellCutE_eq M O hV l₀ r₀]
  exact BimCat.unitLeft_cutObj (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀)) Wc
    (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))

/-- **The joint crossing descends through the pads to the opened mixed exchange** (Lemmas 15.16 and 15.17): the
compression of `F(τ)` by the corner isometries `k` of the two shores, tensored with the pad `S = eW`, is carried by
the cabled restricted Morita factors to the joint crossing on the pad. -/
theorem cellCross_descent_twist :
    (((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ▷ PRC (LetM)) ≫
      padPair (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
        (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false)) =
    padPair (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
        (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true)) ≫
      (PRC (LetM) ◁ (CrossE).hom) := by
  have h2 := whiskerRight_eq_of_cut (E := PRC (LetM))
    (tensorHom_unitLeft_whiskerRight (cellPos_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false)
      (cellPos_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true)
      (cellPos_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀))
    (tensorHom_unitLeft_whiskerRight (cellPos_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ true)
      (cellPos_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ false)
      (cellPos_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀))
    (cellCross_cut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
  exact (congrArg (· ≫ padPair (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
    (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))) h2).symm.trans
    (cellCross_descent M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

/-- The restricted Morita factor of each shore at the pad of the matching cut is unitary. -/
theorem cellPadChi_unitary (b : Bool) :
    Detectors.restrictChi BimCat.bimMonoidalDagger (SDc b).X.chiL (IM b) ≫
        adjB (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc b).X.chiL (IM b)) = 𝟙 _ ∧
      adjB (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc b).X.chiL (IM b)) ≫
        Detectors.restrictChi BimCat.bimMonoidalDagger (SDc b).X.chiL (IM b) = 𝟙 _ :=
  Detectors.restrictChi_unitary (d := BimCat.bimMonoidalDagger) _ (SDc b).X.chiL_unitary
    (cellPadIM_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b)
    (ReadWords.Shores.extPadJoint_commL (R := O.res) (hV := hV) (act₀ := actc) (m' := Sum.inr (LetM))
      (cellCutE_commD M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR l₀ r₀ b)
      (cellPadIM_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ b))

/-- **The two-letter left padding changes at the matching cut carry the joint crossing to the compressed opened mixed
exchange** (Lemmas 15.16 and 15.17). -/
theorem cellCross_padLeft (W H : BimCat (cornerRefFrobenius hV)) :
    ((PRC (LetM) ◁ ((CrossE).hom ▷ W)) ▷ H) ≫
        (((PRC (LetM) ◁ (α_ (SDc true).probe.obj (SDc false).probe.obj W).hom) ▷ H) ≫
          padLeftMap BimCat.bimMonoidalDagger
            (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true))
            ((SDc false).probe.obj ⊗ W) H ≫
          ((SDc true).X.DF.obj ◁ padLeftMap BimCat.bimMonoidalDagger
            (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false)) W H)) =
      (((PRC (LetM) ◁ (α_ (SDc false).probe.obj (SDc true).probe.obj W).hom) ▷ H) ≫
          padLeftMap BimCat.bimMonoidalDagger
            (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc false).X.chiL (IM false))
            ((SDc true).probe.obj ⊗ W) H ≫
          ((SDc false).X.DF.obj ◁ padLeftMap BimCat.bimMonoidalDagger
            (Detectors.restrictChi BimCat.bimMonoidalDagger (SDc true).X.chiL (IM true)) W H)) ≫
        (α_ (SDc false).X.DF.obj (SDc true).X.DF.obj ((PRC (LetM) ⊗ W) ⊗ H)).inv ≫
        (((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ▷ ((PRC (LetM) ⊗ W) ⊗ H)) ≫
        (α_ (SDc true).X.DF.obj (SDc false).X.DF.obj ((PRC (LetM) ⊗ W) ⊗ H)).hom :=
  padLeftMap_pair_descent (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))
    (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ false)
    (cellPadChi_unitary M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ true)
    (cellCross_descent_twist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz) W H

/-- **The compressed opened mixed exchange keeps the ranges of the corner isometries** (each position of the cell
commutes with both S-host algebras): `(k_L ⊗ k_R) F(τ) (k_R ⊗ k_L)^* (k_R ⊗ k_L) = (k_L ⊗ k_R) F(τ)`. -/
theorem cellTwist_range :
    ((kL ⊗ₘ kR) ≫ TwS ≫ (adjB kR ⊗ₘ adjB kL)) ≫ (kR ⊗ₘ kL) = (kL ⊗ₘ kR) ≫ TwS :=
  twist_cut_range (d := BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)) TwS
    (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.kiso
    (cellSL M O hV hp pDL pAR pL1 pLv pAL (l₀, r₀)).H.krange
    (cellSR M O hV hp pAR pAL pR1 pRv pDR (l₀, r₀)).H.krange
    (M.rightSide.otherPos_calA O hV hp pDR (M.outerFamily.slotAt O.sort true r₀))
    (M.leftPosS_calA O hV hp pDL l₀)

end SymPlGH.Evaluation.Odd.Record
