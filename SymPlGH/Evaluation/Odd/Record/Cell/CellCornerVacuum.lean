module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJointCorner
public import SymPlGH.Evaluation.Odd.Structure.ShoreVacuum
public import SymPlGH.Evaluation.Odd.Fine.VacuumCupInvariant

/-!
# The vacua of the descended probes read on the corners of the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (`eP = Pe = e calA`; the vacuum `P_B` acting on the probe in the middle), Lemma 15.17 (the vacua of
the two probes).

At a cell `c` of the support pair, with the corners `e calD`, `e calA` read into the two descended probes
(`cellIncB`, `cellIncA`):

* `cellIncB_probeVac`, `cellIncA_probeVac`: **the vacuum of each descended probe, read on the corner of the cell, is
  the cut of the opened vacuum `F(P₀)`** by the splitting of the corner.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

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
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV c : Matrix (Fin r) (Fin r) ℂ))


set_option maxHeartbeats 4000000 in
/-- **The vacuum of the mirror descended probe, read on the corner `e calD` of the cell, is the cut of the opened
vacuum of `D_R`** by the splitting of the corner. -/
theorem cellIncB_probeVac (ν : M.rightSide.Vacuum) :
    cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        M.rightSide.probeVac ν O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
          (M.outerFamily.sort_slotAt false c.1) ≫
        BimCat.adj (cellIncB M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) =
      (M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz).cut (M.rightSide.vacOpen ν O hV hp pDR) := by
  have hg := M.rightSide.vacCut_hostComm ν O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
    (M.outerFamily.sort_slotAt false c.1)
  have hgh := CentralSplit.cut_comp_j
    (S := M.rightSide.vacSplit O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1))
    (M.rightSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort false c.1) pDR pAL pR1 pRv
      (M.outerFamily.sort_slotAt false c.1)).krange (M.rightSide.vacOpen ν O hV hp pDR)
  have a := probeFineIncl_descend_cut
    (he := BimCat.cutEnd_evNorm (cellSR M O hV hp pAR pAL pR1 pRv pDR c).htr (cellSR M O hV hp pAR pAL pR1 pRv
      pDR c).hca (cellSR M O hV hp pAR pAL pR1 pRv pDR c).hc)
    (G := (cellSR M O hV hp pAR pAL pR1 pRv pDR c).seedData)
    (SD := M.cellSplitDRight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (SP := M.cellSplitRight O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (SZ := M.cellSplitCalARight O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (k := (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.k)
    (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.kiso (cellSR M O hV hp pAR pAL pR1 pRv pDR c).H.krange
    (M.cellPos_shorePos_right O hV hp pDR pAL pR1 pRv c) (M.cellSplitDRight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz)
    (M.cellSplitRight_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalARight_range O hV hp pDR pAL pR1 pRv c hVe hpe hVz) hg hgh
  exact a

set_option maxHeartbeats 4000000 in
/-- **The vacuum of the left descended probe, read on the corner `e calA` of the cell, is the cut of the opened
vacuum of `D_L`** by the splitting of the corner. -/
theorem cellIncA_probeVac (ν : M.leftSide.Vacuum) :
    cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz ≫
        M.leftSide.probeVac ν O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
          (M.outerFamily.sort_slotAt true c.2) ≫
        BimCat.adj (cellIncA M O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR c hVe hpe hVz) =
      (M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz).cut (M.leftSide.vacOpen ν O hV hp pDL) := by
  have hg := M.leftSide.vacCut_hostComm ν O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
    (M.outerFamily.sort_slotAt true c.2)
  have hgh := CentralSplit.cut_comp_j
    (S := M.leftSide.vacSplit O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2))
    (M.leftSide.shoreHost O hV hp (M.outerFamily.slotAt O.sort true c.2) pDL pAR pL1 pLv
      (M.outerFamily.sort_slotAt true c.2)).krange (M.leftSide.vacOpen ν O hV hp pDL)
  have a := probeFineIncl_descend_cut
    (he := BimCat.cutEnd_evNorm (cellSL M O hV hp pDL pAR pL1 pLv pAL c).htr (cellSL M O hV hp pDL pAR pL1 pLv
      pAL c).hca (cellSL M O hV hp pDL pAR pL1 pLv pAL c).hc)
    (G := (cellSL M O hV hp pDL pAR pL1 pLv pAL c).seedData)
    (SD := M.cellSplitDLeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (SP := M.cellSplitLeft O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (SZ := M.cellSplitCalALeft O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (k := (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.k)
    (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.kiso (cellSL M O hV hp pDL pAR pL1 pLv pAL c).H.krange
    (M.cellPos_shorePos_left O hV hp pDL pAR pL1 pLv c) (M.cellSplitDLeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz)
    (M.cellSplitLeft_range O hV hp pDL pDR pAL pAR pL1 pLv pR1 pRv c hVe hpe hVz)
    (M.cellSplitCalALeft_range O hV hp pDL pAR pL1 pLv c hVe hpe hVz) hg hgh
  exact a

end SymPlGH.Evaluation.Odd.Record
