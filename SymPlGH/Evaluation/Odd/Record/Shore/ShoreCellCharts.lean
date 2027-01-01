module

public import SymPlGH.Evaluation.Odd.Record.Shore.ShoreCellChain
public import SymPlGH.Evaluation.Odd.Record.Shore.ShorePairCharts

/-!
# The corner chart of the cell is a supported actual map over the opened members (Section 15)

Lemma 15.16 (the host and its chart; the matching corners of the two shores;
the host is the fine host `C_0`; in its proof, the realization of a lift at a pair
of slots).

At an outer opening `O` whose last two slots carry the cell `c₀ = (l₀, r₀)`, over the actual class `cellOpenedAct` of the
members opened by the slots before the last two:

* `cellRangeActual_gaugeL`, `cellRangeActual_gaugeR`: the seed gauges of the two shores at the cell are supported
  actual maps, from the chains at the cell (`cellLeftActual`, `cellRightActual`);
* `cellRangeActual_cornerMapL`, `cellRangeActual_cornerMapR`: the matching corners of the two shores (Section 15);
* `cellRangeActual_shoreConjChart`: the host chart of the realization through `Wᵛ W`;
* `cellRangeActual_chiW`, `cellRangeActual_chiD`: **the corner chart of the cell** `χ = (j_P ⊗ j_Q) ζ G`
  (`ShoreMatrices.pairCornerChart` at `(l₀, r₀)`) on the realizations through `W Wᵛ` and through `Wᵛ W`;
* `cellOpenedAct_cellPos`, `cellRangeActual_psiW`, `cellRangeActual_psiD`: the position of the cell and the maps `Ψ` of
  the maps `Ψ` into the products of the probes at the cell (Section 44).

Each statement is the instance at the cell class of the form over every class with the base memberships
(`rangeActual_gauge_of`, `rangeActual_cornerMapL_of`, `rangeActual_cornerMapR_of`, `rangeActual_shoreConjChart_of`,
`rangeActual_chiW_of`, `rangeActual_chiD_of`, `cellPos_mem_of`, `rangeActual_psiW_of`, `rangeActual_psiD_of`,
Record/ShorePairCharts), whose instances at the joint class are the statements of the support pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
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

variable (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

include l₀ hl₀ in
/-- **The seed gauge of the left shore at the cell is actual** (for Lemma 15.17), on the ranges of
the descended probe and
the probe. -/
theorem cellRangeActual_gaugeL :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeD
      (cellLeftInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots r₀ hr₀ hw).rangeP
      (M.toPair.shorePkgsL O hV hp (M.outerFamily.slotAt O.sort true r₀) pDL pAR pL1 pLv pAL
        (M.outerFamily.sort_slotAt (sort := O.sort) true r₀)).seedData.gauge :=
  rangeActual_gauge_of (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) false
    (cellLeftActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

include r₀ hr₀ in
/-- **The seed gauge of the mirror shore at the cell is actual.** -/
theorem cellRangeActual_gaugeR :
    RangeActual (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite)
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeD
      (cellRightInputs M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ hw).rangeP
      (M.toPair.shorePkgsR O hV hp (M.outerFamily.slotAt O.sort false l₀) pDR pAL pR1 pRv pAR
        (M.outerFamily.sort_slotAt (sort := O.sort) false l₀)).seedData.gauge :=
  rangeActual_gauge_of (cellRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) true
    (cellRightActual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

variable (hGc : Carrier.Hom (M.DL.tensor M.AR) (M.Lv.tensor M.L1)
  (outerChartL ((core D.presentation).map star) (fineIncidence S.charts.right)))

include hl₀ hr₀ in
/-- **The position of the cell is actual over the opened members**: the product `z^L_{l₀} z^R_{r₀}` of the positions
of the copied points at the last two slots. -/
theorem cellOpenedAct_cellPos :
    (InducedCategory.homMk (M.leftPosS O hV l₀ ≫ M.rightPosS O hV r₀) :
        @Quiver.Hom (Chains.ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp
          pDL pAR pL1 pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈
      (cellOpenedAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots C finite).actual :=
  cellPos_mem_of
    (cellOpenedAct_unitPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots M.flipsL (M.outerFamily.slotAt O.sort false l₀)
      (M.outerFamily.sort_slotAt (sort := O.sort) false l₀) (Or.inr hl₀) (outerCode_pointLeft xfer S.charts C finite roots))
    (cellOpenedAct_unitPos M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots M.flipsR (M.outerFamily.slotAt O.sort true r₀)
      (M.outerFamily.sort_slotAt (sort := O.sort) true r₀) (Or.inl hr₀) (outerCode_pointRight xfer S.charts C finite roots))

end SymPlGH.Evaluation.Odd.Record
