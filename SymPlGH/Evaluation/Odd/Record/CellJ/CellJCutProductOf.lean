module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitJoin
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLaws
public import SymPlGH.Evaluation.Odd.Record.PadGradePoints
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostReads
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJJoin
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutCentreOpen
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two centre products at the cell, read from the carriers (Lemma 15.17, the reading of the diagonal)

Lemma 15.17 (the cut range `J = (D ⊗ D) J′` of the end cuts and the product between the
cut ranges), Lemma 15.17 (`Λ_0 = Z`), Section 15
(equations between lifted maps hold when they hold at the matching cut).

At the cell, with the end cut read from an end cut of a fine cut (`CellEndCutReadsOf`) whose maps are those of an end
cut, and a map `Π` of the host letter read as the vacuum-cut grade-zero loop `e Λ` of the carriers, both unit legs carry
the product of the host between the copies of `Π` to the product between the cut ranges:

* `firstCutProduct_cellOf`: `((Π d₁) ⊗ (Π d₁)) ≫ (J ⊗ J) ≫ v ≫ J = ((Π ⊗ Π) ≫ μ ≫ Π) ≫ Π ≫ d₁`,
  `d₁ = ρ⁻¹ ≫ (1 ⊗ η)` (`FineCut.first_cut_product_open`);
* `secondCutProduct_cellOf`: the same for the second unit leg `d₂ = λ⁻¹ ≫ (η ⊗ 1)`.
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
open scoped Notation.Rg

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JUnitC

without_info_trees
open scoped Notation.JMulC

without_info_trees
open scoped Notation.RawC

without_info_trees
open scoped Notation.DC

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.PJ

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
open scoped Notation.Ev

without_info_trees
open scoped Notation.PXo

without_info_trees
open scoped Notation.UPr_2

without_info_trees
open scoped Notation.JCR

without_info_trees
open scoped Notation.JCM

without_info_trees
open scoped Notation.P3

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


open scoped Notation.matC

set_option maxHeartbeats 2400000 in
/-- **The first unit leg at the cell carries the product of the host between the copies of `Π` to the product
between the cut ranges** (Lemma 15.17), read from `FineCut.first_cut_product_open`. -/
theorem firstCutProduct_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c)
    (hm : c.vacuum.EndCutMaps Dw) {Pzc : (Co) ⟶ (Co)} {ΦP : (PXo) ⟶ (PXo)}
    (hPr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) Pzc ΦP)
    (hP : matC ΦP = PassedCarrier.mat (c.cVacE ≫ c.cLoop)) :
    ((Pzc ≫ (ρ_ (Co)).inv ≫ (𝟙 (Co) ⊗ₘ (etaC))) ⊗ₘ (Pzc ≫ (ρ_ (Co)).inv ≫ (𝟙 (Co) ⊗ₘ (etaC)))) ≫
        cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
          lxfer hVe hpe hVz Dm =
      ((Pzc ⊗ₘ Pzc) ≫ (muC) ≫ Pzc) ≫ Pzc ≫ (ρ_ (Co)).inv ≫ (𝟙 (Co) ⊗ₘ (etaC)) := by
  obtain ⟨ΦV, hVr, hVc⟩ := cellJCutMulRaw_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hUc := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hMc := cellHostMul_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw c
  have hρ := readsL₂_rightUnitor_inv' (QCn) (PJ true).left_cancel (PJ true).right_cancel
  have hleg := Detectors.PaddingPresentations.readsL₂_comp hρ
    (Detectors.PaddingPresentations.readsL₂_tensor (Detectors.PaddingPresentations.readsL₂_id (QCn)) hU)
  have hleg' := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul ((Coord.mat_tensorHom _ _).trans
      (congrArg₂ (fun a b => a ⊗ₖ b) (Coord.mat_id (PXo)) hUc)) (Coord.mat_rightUnitor_inv (PXo)))
  have hlegC := (PassedCarrier.mat_comp (ρ_ c.cHost).inv (c.cHost ◁ c.cHostUnit)).trans
    (congrArg₂ HMul.hMul (PassedCarrier.mat_whiskerLeft c.cHost c.cHostUnit) (PassedCarrier.mat_rightUnitor_inv
    c.cHost))
  have hL := hleg'.trans hlegC.symm
  have hPL := Detectors.PaddingPresentations.readsL₂_comp hPr hleg
  have h1 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hPL hPL) hVr
  have h2 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_tensor hPr hPr) (Detectors.PaddingPresentations.readsL₂_comp hM hPr)) hPL
  refine readsL₂_eq_of_reading_eq h1 h2 ?_
  have hPLc := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hL hP).trans
    (PassedCarrier.mat_comp (c.cVacE ≫ c.cLoop) (firstLegIn c.cHost c.cHostUnit)).symm)
  have hT := (Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hPLc hPLc).trans
    (PassedCarrier.mat_tensorHom ((c.cVacE ≫ c.cLoop) ≫ firstLegIn c.cHost c.cHostUnit)
      ((c.cVacE ≫ c.cLoop) ≫ firstLegIn c.cHost c.cHostUnit)).symm)
  have l := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hVc hT).trans (PassedCarrier.mat_comp _ _).symm)
  have hPP := (Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hP hP).trans
    (PassedCarrier.mat_tensorHom (c.cVacE ≫ c.cLoop) (c.cVacE ≫ c.cLoop)).symm)
  have hMP := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hP hMc).trans
    (PassedCarrier.mat_comp c.cHostMul (c.cVacE ≫ c.cLoop)).symm)
  have hz := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hMP hPP).trans (PassedCarrier.mat_comp _ _).symm)
  have r := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hPLc hz).trans (PassedCarrier.mat_comp _ _).symm)
  have hb : (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT ≫ c.cJCutRangeW Dc =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc := by
    rw [← Category.assoc, c.cJCutRangeW_pairMulRawT, Category.assoc]
  have e := (congrArg (fun k => (((c.cVacE ≫ c.cLoop) ≫ firstLegIn c.cHost c.cHostUnit) ⊗ₘ
    ((c.cVacE ≫ c.cLoop) ≫ firstLegIn c.cHost c.cHostUnit)) ≫ k) hb).symm.trans (c.first_cut_product_open hm h.opens)
  exact l.trans ((congrArg PassedCarrier.mat e).trans r.symm)

set_option maxHeartbeats 2400000 in
/-- **The second unit leg at the cell carries the product of the host between the copies of `Π` to the product
between the cut ranges** (Lemma 15.17), read from `FineCut.second_cut_product_open`. -/
theorem secondCutProduct_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c)
    (hm : c.vacuum.EndCutMaps Dw) {Pzc : (Co) ⟶ (Co)} {ΦP : (PXo) ⟶ (PXo)}
    (hPr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) Pzc ΦP)
    (hP : matC ΦP = PassedCarrier.mat (c.cVacE ≫ c.cLoop)) :
    ((Pzc ≫ (λ_ (Co)).inv ≫ ((etaC) ⊗ₘ 𝟙 (Co))) ⊗ₘ (Pzc ≫ (λ_ (Co)).inv ≫ ((etaC) ⊗ₘ 𝟙 (Co)))) ≫
        cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
          lxfer hVe hpe hVz Dm =
      ((Pzc ⊗ₘ Pzc) ≫ (muC) ≫ Pzc) ≫ Pzc ≫ (λ_ (Co)).inv ≫ ((etaC) ⊗ₘ 𝟙 (Co)) := by
  obtain ⟨ΦV, hVr, hVc⟩ := cellJCutMulRaw_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hUc := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hMc := cellHostMul_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw c
  have hρ := Detectors.PaddingPresentations.readsL₂_leftUnitor_inv' (QCn) (PJ true).left_cancel (PJ true).right_cancel
  have hleg := Detectors.PaddingPresentations.readsL₂_comp hρ
    (Detectors.PaddingPresentations.readsL₂_tensor hU (Detectors.PaddingPresentations.readsL₂_id (QCn)))
  have hleg' := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul ((Coord.mat_tensorHom _ _).trans
      (congrArg₂ (fun a b => a ⊗ₖ b) hUc (Coord.mat_id (PXo)))) (Coord.mat_leftUnitor_inv (PXo)))
  have hlegC := (PassedCarrier.mat_comp (λ_ c.cHost).inv (c.cHostUnit ▷ c.cHost)).trans
    (congrArg₂ HMul.hMul (PassedCarrier.mat_whiskerRight c.cHostUnit c.cHost) (PassedCarrier.mat_leftUnitor_inv
    c.cHost))
  have hL := hleg'.trans hlegC.symm
  have hPL := Detectors.PaddingPresentations.readsL₂_comp hPr hleg
  have h1 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hPL hPL) hVr
  have h2 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_tensor hPr hPr) (Detectors.PaddingPresentations.readsL₂_comp hM hPr)) hPL
  refine readsL₂_eq_of_reading_eq h1 h2 ?_
  have hPLc := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hL hP).trans
    (PassedCarrier.mat_comp (c.cVacE ≫ c.cLoop) (secondLegIn c.cHost c.cHostUnit)).symm)
  have hT := (Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hPLc hPLc).trans
    (PassedCarrier.mat_tensorHom ((c.cVacE ≫ c.cLoop) ≫ secondLegIn c.cHost c.cHostUnit)
      ((c.cVacE ≫ c.cLoop) ≫ secondLegIn c.cHost c.cHostUnit)).symm)
  have l := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hVc hT).trans (PassedCarrier.mat_comp _ _).symm)
  have hPP := (Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hP hP).trans
    (PassedCarrier.mat_tensorHom (c.cVacE ≫ c.cLoop) (c.cVacE ≫ c.cLoop)).symm)
  have hMP := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hP hMc).trans
    (PassedCarrier.mat_comp c.cHostMul (c.cVacE ≫ c.cLoop)).symm)
  have hz := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hMP hPP).trans (PassedCarrier.mat_comp _ _).symm)
  have r := (Coord.mat_comp _ _).trans ((congrArg₂ HMul.hMul hPLc hz).trans (PassedCarrier.mat_comp _ _).symm)
  have hb : (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT ≫ c.cJCutRangeW Dc =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc := by
    rw [← Category.assoc, c.cJCutRangeW_pairMulRawT, Category.assoc]
  have e := (congrArg (fun k => (((c.cVacE ≫ c.cLoop) ≫ secondLegIn c.cHost c.cHostUnit) ⊗ₘ
    ((c.cVacE ≫ c.cLoop) ≫ secondLegIn c.cHost c.cHostUnit)) ≫ k) hb).symm.trans (c.second_cut_product_open hm h.opens)
  exact l.trans ((congrArg PassedCarrier.mat e).trans r.symm)
