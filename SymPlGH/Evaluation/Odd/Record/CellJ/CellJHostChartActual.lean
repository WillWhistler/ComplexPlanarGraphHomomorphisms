module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostPadActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairCross
public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellCharts
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host letters on the pad is a supported actual map (Section 15)

Lemma 15.16, Section 15 (`C := S Sᵛ` is the fine host `C_0`),
Lemma 15.17 (the C-actions on `Wᵛ e` and `eW`), Section 15 (a map of words in range
letters is a supported actual map when its transport is actual).

At the cell of the last pair of slots, over the members opened by the slots before them:

* `cellHostPad_rangeActual`: the chart of the host letters on the pad, included into `W Wᵛ`, is range-actual
  (`JointBase.rangeActual_cellHostPad` at the class of the opened members);
* `cellExtHostPad_actual`: **it is a supported actual map** on the words with the projection letters, from the two
  probes `Q P` to `W Wᵛ`;
* `RNatCell.jHostChartL_actual`: **the chart of the host letters on the pad as a map of words is actual** at the cell.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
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

open scoped RNatCell.Notation.Core Notation.ExtC Notation.PRC RNatCell.Notation.EActC

set_option hygiene false in
local notation "HostPad" =>
  BimCat.adj (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz ⊗ₘ
      cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR (l₀, r₀) hVe hpe hVz) ≫
    ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv (l₀, r₀) hVe hpe hVz).j ⊗ₘ
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv (l₀, r₀) hVe hpe hVz).j) ≫
    M.cellPadChart O hV hp pDL pDR pAL pR1 pRv pAR pL1 (l₀, r₀) ≫
    BimCat.cutPairIncl (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
      (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))

/-- **The chart of the host letters on the pad, included into `W Wᵛ`, is range-actual** over the members opened by the
slots before the last two. -/
theorem cellHostPad_rangeActual :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (rangeTensor _ (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
          hw).rangeP
        (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeP)
      (rangeTensor _ (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀
          hw).rW
        (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeWd)
      (HostPad) :=
  (jointBase_cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
      (C := C) (finite := finite)).rangeActual_cellHostPad hw (l₀, r₀)
    (cellOpenedAct_posUnitCell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀)
    (cellOpenedAct_posUnitCellL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀)
    (cellOpenedAct_cellPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    hVe hpe hVz
    (cellRangeActual_gaugeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellRangeActual_gaugeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The chart of the host letters on the pad, included into `W Wᵛ`, is a supported actual map** on the words with
the projection letters (for Lemma 15.17), from the two probes `Q P` to `W Wᵛ`. -/
theorem cellExtHostPad_actual :
    (InducedCategory.homMk (HostPad) : (ExtC).Q.obj ⊗ (ExtC).P.obj ⟶ (ExtC).W ⊗ (ExtC).Wd) ∈ (EActC).actual := by
  have hC : (InducedCategory.homMk (HostPad) : (Core).Q.obj ⊗ (Core).P.obj ⟶ (Core).W ⊗ (Core).Wd) ∈
      (cellChainAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).actual :=
    mem_rangeLetterAct_of_transport _
      (cellHostPad_rangeActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
  have hE := ReadWords.extAct_inl _ _ _ _ _ _ hC
  have e : ReadWords.inlHom (B' := PRC) (InducedCategory.homMk (HostPad) :
      (Core).Q.obj ⊗ (Core).P.obj ⟶ (Core).W ⊗ (Core).Wd) =
      (InducedCategory.homMk (HostPad) : (ExtC).Q.obj ⊗ (ExtC).P.obj ⟶ (ExtC).W ⊗ (ExtC).Wd) := by
    apply InducedCategory.hom_ext
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ (HostPad) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (HostPad)
    simp only [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  exact (congrArg (· ∈ (EActC).actual) e).mp hE

set_option hygiene false in
local notation "PadIC" => BimCat.cutPairIncl (M.cellPos O hV (l₀, r₀)) (M.cellPos_central O hV (l₀, r₀))
  (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV (l₀, r₀)) (M.cellPos_star O hV (l₀, r₀))

/-- The chart of the host letters on the pad followed by the inclusion of the pad, spelled out. -/
theorem cellJHostChart_comp_pad :
    cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz ≫ (PadIC) = (HostPad) := by
  unfold cellJHostChart
  simp only [Category.assoc]
  rfl

/-- **The chart of the host letters on the pad, included into `W Wᵛ`, is a supported actual map** (for Lemma 15.17). -/
theorem cellExtJHostChart_actual :
    (InducedCategory.homMk (cellJHostChart M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
        hl₀ r₀ hr₀ hw hVe hpe hVz ≫ (PadIC)) : (ExtC).Q.obj ⊗ (ExtC).P.obj ⟶ (ExtC).W ⊗ (ExtC).Wd) ∈
      (EActC).actual := by
  have e := cellJHostChart_comp_pad M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz
  exact (congrArg (fun f => (InducedCategory.homMk f : (ExtC).Q.obj ⊗ (ExtC).P.obj ⟶ (ExtC).W ⊗ (ExtC).Wd) ∈
    (EActC).actual) e).mpr (cellExtHostPad_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)

namespace RNatCell

variable {M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw}
  (Y : RNatCell S C finite)

open scoped Notation.EActY

/-- **The chart of the host letters on the pad as a map of words is actual** at the cell (for Lemma 15.17). -/
theorem jHostChartL_actual : Y.jHostChartL.hom ∈ (EActY).actual := by
  have h := cellExtJHostChart_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
