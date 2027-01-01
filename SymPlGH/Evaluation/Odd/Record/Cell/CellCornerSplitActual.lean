module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostPadActual
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The corners of the probes in the fine host are range-actual (Lemmas 15.16 and 15.17)

Lemma 15.17 (`S = e F_A(V)`, the subalgebras `e calA_A e`, `e calD_A e`), Lemma 15.16 (the fine host `C = D_R ⊗ D_L`).

* `JointBase.rangeActual_cellCornerSplit`: **the map `(j_R ⊗ j_L)^* (i_B ⊗ i_A)` from the fine host `F(D_R) ⊗ F(D_L)`
  through the corners `e calD ⊗ e calA` into the two descended probes is range-actual**, on the base letters of
  `F(D_R)`, `F(D_L)` and the range letters of the probes: the map whose reading at the copied point pair carries the
  labels of the fine host to the coordinates of the probe letters.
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

section JointPad

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {M : pair.ShoreMatrices C finite S.charts}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  {xfer : FineToLocal D period M.X hl hr}
  {O : OuterOpening S.outer} {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  {hV : CornerData O.res.refAlg V} {hp : V * Vᴴ ∈ O.res.refAlg}
  {pDL : CPass O.res V M.DL} {pAR : CPass O.res V M.AR} {pL1 : CPass O.res V M.L1}
  {pLv : CPass O.res V M.Lv} {pAL : CPass O.res V M.AL} {pR1 : CPass O.res V M.R1}
  {pRv : CPass O.res V M.Rv} {pDR : CPass O.res V M.DR} {positive : 0 < q}
  {conj : D.presentation.field.K →+* D.presentation.field.K}
  {keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a)}
  {roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n}
  {act : ActualClass (ReadWords.dagger (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR
    pL1 pLv pAL pR1 pRv pDR) BimCat.bimMonoidalDagger)}
  (hb : JointBase M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
    conj keep roots act)

section Cell

variable (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (posi : (InducedCategory.homMk (M.leftSide.posUnit O hV (M.outerFamily.slotAt O.sort true c.2)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
  (posi' : (InducedCategory.homMk (M.rightSide.posUnit O hV (M.outerFamily.slotAt O.sort false c.1)) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)
  (hpos : (InducedCategory.homMk (M.leftPosS O hV c.1 ≫ M.rightPosS O hV c.2) :
      @Quiver.Hom (ReadWords.Words (jointRead M xfer (mirrorR1 M) (mirrorRv M) (rightFine M xfer) O hV hp pDL pAR pL1
        pLv pAL pR1 pRv pDR)) _ .empty .empty) ∈ act.actual)

open scoped RNatCell.Notation.SIL_SIR_etc

include hpos in
/-- **The corners of the probes in the fine host are range-actual** (Lemma 15.17): `(j_R ⊗ j_L)^* (i_B ⊗ i_A)` from
`F(D_R) ⊗ F(D_L)` to the two descended probes, for range-actual seed gauges of the two shores. -/
theorem JointBase.rangeActual_cellCornerSplit {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ}
    (hVe : CornerData (cornerAlg hV) Ve) (hpe : Ve * Veᴴ ∈ cornerAlg hV)
    (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))
    (gaugeL : RangeActual act (SIL).rangeD (SIL).rangeP (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData.gauge)
    (gaugeR : RangeActual act (SIR).rangeD (SIR).rangeP (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData.gauge) :
    RangeActual act (rangeTensor _ (SIR).rD (SIL).rD) (rangeTensor _ (SIR).rangeP (SIL).rangeP)
      (BimCat.adj ((M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).j ⊗ₘ
          (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).j) ≫
        (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ⊗ₘ
          cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz)) := by
  have hA := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hca
      (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData (M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz) (SIL).rangeD (SIL).rangeP (SIL).rD
    (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz) gaugeL (SIL).j_d
  have hB := RangeActual.probeFineIncl hpos
    (BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hca
      (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData (M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz) (SIR).rangeD (SIR).rangeP (SIR).rD
    (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz) gaugeR (SIR).j_d
  have hjA := RangeActual.split_j hpos (SIL).rD (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
  have hjB := RangeActual.split_j hpos (SIR).rD (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
  exact ((hjB.tensor hjA).adjoint.comp (hB.tensor hA)).congr rfl

end Cell

end JointPad

end SymPlGH.Evaluation.Odd.Record
