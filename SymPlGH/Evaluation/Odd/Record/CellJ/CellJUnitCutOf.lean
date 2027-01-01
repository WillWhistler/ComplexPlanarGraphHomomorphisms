module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitJoin
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLaws
public import SymPlGH.Evaluation.Odd.Record.PadGradePoints
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutCentreOpen
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two unit cuts at the cell, read from the carriers (Lemma 15.17, the reading of the diagonal)

Lemma 15.17 (the cut range `J = (D ⊗ D) J′` of the end cuts), Lemma 15.17 (`Λ_0 = Z`), Section 15 (equations
between lifted maps hold when they hold at the matching cut).

At the cell, with the end cut read from an end cut of a fine cut (`CellEndCutReadsOf`) whose maps are those of an end
cut, and a map `Π` of the host letter read as the vacuum-cut grade-zero loop `e Λ` of the carriers:

* `firstUnitCut_cellOf`: **the cut range fixes the first unit leg on the centre**:
  `(ρ⁻¹ ≫ (1 ⊗ η)) ≫ J = Π ≫ ρ⁻¹ ≫ (1 ⊗ η)`;
* `secondUnitCut_cellOf`: the same for the second unit leg `λ⁻¹ ≫ (η ⊗ 1)`.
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
/-- **The cut range at the cell fixes the first unit leg on the centre** (Lemma 15.17), read from the
carrier identity `d₁ ≫ J = (e Λ) ≫ d₁` (`FineCut.first_unit_cut_open`). -/
theorem firstUnitCut_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hm : c.vacuum.EndCutMaps Dw) {Pzc : (Co) ⟶ (Co)} {ΦP : (PXo) ⟶ (PXo)}
    (hPr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) Pzc ΦP)
    (hP : matC ΦP = PassedCarrier.mat (c.cVacE ≫ c.cLoop)) :
    ((ρ_ (Co)).inv ≫ (𝟙 (Co) ⊗ₘ (etaC))) ≫ (JCR Dm) = Pzc ≫ (ρ_ (Co)).inv ≫ (𝟙 (Co) ⊗ₘ (etaC)) := by
  obtain ⟨ΦJ, hJr, hJc⟩ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hUc := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hρ := readsL₂_rightUnitor_inv' (QCn) (PJ true).left_cancel (PJ true).right_cancel
  have hleg := Detectors.PaddingPresentations.readsL₂_comp hρ
    (Detectors.PaddingPresentations.readsL₂_tensor (Detectors.PaddingPresentations.readsL₂_id (QCn)) hU)
  have h1 := Detectors.PaddingPresentations.readsL₂_comp hleg hJr
  have h2 := Detectors.PaddingPresentations.readsL₂_comp hPr hleg
  refine readsL₂_eq_of_reading_eq h1 h2 ?_
  have e := congrArg PassedCarrier.mat (c.first_unit_cut_open hm h.opens)
  simp only [firstLegIn, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft,
    PassedCarrier.mat_rightUnitor_inv, Matrix.mul_assoc] at e
  have hleg' := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul ((Coord.mat_tensorHom _ _).trans
    (congrArg₂ (fun a b => a ⊗ₖ b) (Coord.mat_id (PXo)) hUc)) (Coord.mat_rightUnitor_inv (PXo)))
  have lhs := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hJc hleg')
  have rhs := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hleg' (hP.trans (PassedCarrier.mat_comp _ _)))
  refine lhs.trans (Eq.trans ?_ (e.trans (Eq.trans ?_ rhs.symm)))
  · rfl
  · exact (Matrix.mul_assoc _ _ _).symm

set_option maxHeartbeats 2400000 in
/-- **The cut range at the cell fixes the second unit leg on the centre** (Lemma 15.17), read from
`FineCut.second_unit_cut_open`. -/
theorem secondUnitCut_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hm : c.vacuum.EndCutMaps Dw) {Pzc : (Co) ⟶ (Co)} {ΦP : (PXo) ⟶ (PXo)}
    (hPr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) Pzc ΦP)
    (hP : matC ΦP = PassedCarrier.mat (c.cVacE ≫ c.cLoop)) :
    ((λ_ (Co)).inv ≫ ((etaC) ⊗ₘ 𝟙 (Co))) ≫ (JCR Dm) = Pzc ≫ (λ_ (Co)).inv ≫ ((etaC) ⊗ₘ 𝟙 (Co)) := by
  obtain ⟨ΦJ, hJr, hJc⟩ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have hU := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hUc := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hlu := Detectors.PaddingPresentations.readsL₂_leftUnitor_inv' (QCn) (PJ true).left_cancel
    (PJ true).right_cancel
  have hleg := Detectors.PaddingPresentations.readsL₂_comp hlu
    (Detectors.PaddingPresentations.readsL₂_tensor hU (Detectors.PaddingPresentations.readsL₂_id (QCn)))
  have h1 := Detectors.PaddingPresentations.readsL₂_comp hleg hJr
  have h2 := Detectors.PaddingPresentations.readsL₂_comp hPr hleg
  refine readsL₂_eq_of_reading_eq h1 h2 ?_
  have e := congrArg PassedCarrier.mat (c.second_unit_cut_open hm h.opens)
  simp only [secondLegIn, PassedCarrier.mat_comp, PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_leftUnitor_inv, Matrix.mul_assoc] at e
  have hleg' := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul ((Coord.mat_tensorHom _ _).trans
    (congrArg₂ (fun a b => a ⊗ₖ b) hUc (Coord.mat_id (PXo)))) (Coord.mat_leftUnitor_inv (PXo)))
  have lhs := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hJc hleg')
  have rhs := (Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hleg' (hP.trans (PassedCarrier.mat_comp _ _)))
  refine lhs.trans (Eq.trans ?_ (e.trans (Eq.trans ?_ rhs.symm)))
  · rfl
  · exact (Matrix.mul_assoc _ _ _).symm

end SymPlGH.Evaluation.Odd.Record
