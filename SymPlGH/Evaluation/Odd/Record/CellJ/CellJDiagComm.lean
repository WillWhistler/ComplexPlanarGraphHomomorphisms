module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJDiagCell
public import SymPlGH.Evaluation.Odd.Record.FineCutDiagCommT
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLaws
public import SymPlGH.Evaluation.Odd.Record.PadRestrict
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJBraidCell
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The diagonal ideal of the comparison code is braided commutative at the cell (Lemma 15.17)

Lemma 15.17, Section 15 (equations between lifted maps hold when they hold at the matching cut).

At the cell, with `cellJCross` the passage of a pair of host letters through a pair, cabled from the passage
`r_(J,C)` of the pair through a host letter, and `cellJDiagMul` the product before scaling with the
diagonal of the centre on the left: on two elements of the range `J′`, `cellJDiagMul` after the product is the same
with and without `cellJPairCross` (`cellJDiag_comm_raw`), read from the carriers of any fine cut of the
conjugate-mirror datum.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The braided commutativity on the carriers in the form read at the cell**: the product with the diagonal on the
left written with the compressed cable. -/
theorem cJRange_cJCross_diagT :
    (c.cJRange ⊗ₘ c.cJRange) ≫ c.cJCross ≫ c.cPairMulRawT ≫
        ((λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRawT) =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
        ((λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRawT) := by
  rw [c.cJDiag_pairMulRawT]
  exact c.cJRange_cJCross_jDiagMul

end FineCut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.UReal_cellJ

without_info_trees
open scoped Notation.Real_cellJ

without_info_trees
open scoped Notation.Retr

without_info_trees
open scoped Notation.URet

without_info_trees
open scoped Notation.Hut_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
open scoped Notation.PFam

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Incl_cellJ

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.Symm

without_info_trees
open scoped Notation.Pre

without_info_trees
open scoped Notation.LetM

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.LetH

without_info_trees
open scoped RNatCell.Notation.VL

without_info_trees
open scoped Notation.XoC

without_info_trees
open scoped Notation.PX

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped RNatCell.Notation.UVF

without_info_trees
open scoped RNatCell.Notation.UVT

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.QC

without_info_trees
open scoped Notation.UPr

without_info_trees
open scoped Notation.Ev

without_info_trees
open scoped RNatCell.Notation.Vp

without_info_trees
open scoped RNatCell.Notation.Lam

without_info_trees
open scoped RNatCell.Notation.kk

without_info_trees
open scoped Notation.EtaΦ

without_info_trees
open scoped Notation.MulΦ

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.τc

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.VpΦ

without_info_trees
open scoped Notation.EΦ

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.ΦRg

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.ΦHM

without_info_trees
open scoped Notation.ΦMR

without_info_trees
open scoped Notation.QΦ

without_info_trees
open scoped Notation.RgC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.P3C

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
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))



/-- **The product before scaling with the diagonal of the centre on the left, at the cell.** -/
def cellJDiagMul : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  (λ_ ((Co) ⊗ (Co))).inv ≫ (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz ▷ ((Co) ⊗ (Co))) ≫ (RawC)

set_option maxHeartbeats 4000000 in
/-- **The diagonal ideal is braided commutative at the cell** (Lemma 15.17): on two elements of `J′`, the product with
the diagonal of the centre after the product is the same with and without the passage of the first pair through the
second, from the law on the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellJDiag_comm_raw (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    ((RgC) ⊗ₘ (RgC)) ≫ cellJCross M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz ≫ (RawC) ≫ cellJDiagMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
        conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz =
      ((RgC) ⊗ₘ (RgC)) ≫ (RawC) ≫ cellJDiagMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
        d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hΛr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz hv
  have hΛ := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hχ := cellJCross_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hT
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Fine.readsL₂_leftUnitor_inv (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hQ) hM)
  have hLHS := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
    (Detectors.PaddingPresentations.readsL₂_comp hχ (Detectors.PaddingPresentations.readsL₂_comp hM hL))
  have hRHS := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
    (Detectors.PaddingPresentations.readsL₂_comp hM hL)
  have hj := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hmr := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    d.conjMirror_exch_ft c hTc
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hx := cellJCross_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c hTc
  have hjj := ((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hj hj)).trans
    (PassedCarrier.mat_tensorHom c.cJRange c.cJRange).symm
  have hLc := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hmr
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
            hu)).trans (PassedCarrier.mat_whiskerRight c.cJDiag (c.cHost ⊗ c.cHost)).symm))).trans
        (PassedCarrier.mat_comp (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) c.cPairMulRawT).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv _).trans (PassedCarrier.mat_leftUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (λ_ (c.cHost ⊗ c.cHost)).inv ((c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ c.cPairMulRawT)).symm
  have hML := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hLc hmr)).trans
    (PassedCarrier.mat_comp _ _).symm
  have hXL := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hML hx)).trans
    (PassedCarrier.mat_comp _ _).symm
  have hA := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hXL hjj)).trans
    (PassedCarrier.mat_comp _ _).symm
  have hB := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hML hjj)).trans
    (PassedCarrier.mat_comp _ _).symm
  exact readsL₂_eq_of_reading_eq hLHS hRHS
    ((hA.trans (congrArg PassedCarrier.mat c.cJRange_cJCross_diagT)).trans hB.symm)

end SymPlGH.Evaluation.Odd.Record
