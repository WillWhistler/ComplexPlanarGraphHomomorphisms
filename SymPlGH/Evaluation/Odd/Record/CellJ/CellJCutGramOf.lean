module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutFlatTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The Gram of the comparison code on the range cut by an end-cut map at the cell (Lemma 15.17)

Lemma 15.17 (v v^* on J_(ij) is |H_i cap H_j| times I; by the powers rule it has one
positive eigenvalue n), Lemma 15.17 (the dimension `n` at every pair).

For an end-cut map `D` of the host letter read from block units of a fine cut (`CellEndCutReadsOf`), with the cut
range actual:

* `cJCutGram_pos_cellOf`: the Gram of the product on the cut range is a positive multiple of the cut range;
* `cJCutGram_count_cellOf`: **the Gram of the scaled product is `n J` for a natural number `0 < n ≤ q²`**;
* `cellJCut_gram_carrier_ofOf`, `cellJCut_gram_carrierOf`: a scalar Gram at the cell is the same scalar Gram on the
  carriers;
* `cellJCutFrob_trace_unit_ofOf`, `cellJCutFrob_trace_unitOf`: the flat trace of the projection of the cut code is
  that of the squared norm of its unit.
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
open scoped Notation.JCR

without_info_trees
open scoped Notation.JCM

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
open scoped Notation.EActC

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
  {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 4000000 in
/-- **A scalar Gram of the product between the cut ranges at the cell is the same scalar Gram on the carriers**,
when the padded unit has a coordinate. -/
theorem cellJCut_gram_carrier_ofOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) {ρ : ℂ}
    (hG : (EDagC).adjoint (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm) ≫ cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm = ρ • (JCR Dm))
    (hY : Detectors.PaddingPresentations.UnitNonempty (QC2)) :
    PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc = ρ • c.cJCutRangeW Dc := by
  have rX := cellJCutMulRaw_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  obtain ⟨ΦX, hXr, hXc⟩ := rX
  have rJ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  obtain ⟨ΦJ, hJr, hJc⟩ := rJ
  have hGr := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_adjoint hXr) hXr
  have eΦ := Detectors.PaddingPresentations.readsL₂_coord_eq_of_eq hGr
    (Detectors.PaddingPresentations.readsL₂_smul _ hJr) hG hY
  refine PassedCarrier.hom_ext ?_
  exact ((congrArg₂ HMul.hMul hXc (congrArg Matrix.conjTranspose hXc)).symm.trans
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat eΦ)).trans
    ((SymPlGH.Evaluation.Frames.Coord.mat_smul _ _).trans (congrArg (_ • ·) hJc))

set_option maxHeartbeats 4000000 in
/-- **The Gram of the scaled product at the cell is read as the Gram of the carrier product** (Lemma 15.17): from
`v^* v = n J` with `v = d_B k² · (2)`, the carrier product on the carrier cut range has Gram `|d_B k²|⁻² n J`,
when the padded unit has a coordinate. -/
theorem cellJCut_gram_carrierOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) {n : ℕ} (hgram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm))
    (hs : ((dBc : ℂ) * cellJk M d ^ 2) ≠ 0) (hY : Detectors.PaddingPresentations.UnitNonempty (QC2)) :
    PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) ≫
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc =
      ((starRingEnd ℂ) (((dBc : ℂ) * cellJk M d ^ 2)⁻¹) * ((dBc : ℂ) * cellJk M d ^ 2)⁻¹ * (n : ℂ)) •
        c.cJCutRangeW Dc := by
  have e1 : ((dBc : ℂ) * cellJk M d ^ 2)⁻¹ • (JCM Dm) =
      cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm :=
    inv_smul_smul₀ hs _
  have hG := Structure.gram_smul (EDagC) (((dBc : ℂ) * cellJk M d ^ 2)⁻¹) (n : ℂ) (JCM Dm) (JCR Dm) hgram
  have hG' := (congrArg (fun v => (EDagC).adjoint v ≫ v) e1).symm.trans hG
  exact cellJCut_gram_carrier_ofOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab hG' hY

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The Gram of the product on the cut range at the cell is a positive multiple of the cut range** (the powers
rule, `ReadWords.gram_eq_smul_range`): the end cuts read from block units of a fine cut make the cut range a
self-adjoint idempotent holding the unit and the product, and the cut range is actual. -/
theorem cJCutGram_pos_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) (hJa : (JCR Dm) ∈ (EActC).actual) :
    ∃ r : ℝ, 0 < r ∧ (EDagC).adjoint (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
          hVe hpe hVz Dm) ≫
        cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
          lxfer
          hVe hpe hVz Dm = (r : ℂ) • (JCR Dm) := by
  have hJ' := cellJPrimeLaws_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz c hv hcab
  have hPP := cellEndCutPair_idemOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c h
  have hPa := cellEndCutPair_adjointOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀
    hr₀ hw c h
  have hPe := cellEndCutPair_range_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have hPQ := cellEndCutPair_incl_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
    r₀ hr₀ hw hVe hpe hVz c h
  have huP := cellJUnit_endCutPairOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer c h
  have hclose := cellJCutRange_closeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  have hJ := cJCutRange_eqOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz Dm hPQ
  have hidem := Structure.cut_idem hJ hJ'.idem hPP hPe
  have hadj := Structure.cut_adj (Dg := EDagC) hJ hJ'.adj hPa hPe
  have hunit := Structure.cut_unit hJ hJ'.unit huP
  have hMc : (JCM Dm) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (JCR Dm)) := rfl
  have hMd : (JMulC) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (((Rg) ⊗ₘ (Rg)) ≫ (RawC) ≫ (Rg)) := rfl
  have hul := Structure.cutMul_unit_left' hMc hMd hJ hJ'.idem hPP hPe hclose hunit hJ'.unit_mul
  have hv0 : ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (JCR Dm) ∈ (EActC).actual :=
    (EActC).comp_mem (Detectors.Alpha.actual_tensorHom (EActC) hJa hJa) ((EActC).comp_mem
      (cJMulRaw_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz) hJa)
  have hpow := ReadWords.gram_eq_smul_range (ExtC).finite hidem hadj
    (RangeFrobenius.rangeMul_supp_one hidem _) (ReadWords.unit_smul_whisker _ _ (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) hul)
    ((EActC).comp_mem ((EActC).adjoint_mem hv0) hv0)
  exact hpow

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The Gram of the scaled product on the cut range at the cell is `n J` for a natural number `0 < n ≤ q²`**
(Lemma 15.17: v v^* on J_(ij) is |H_i cap H_j| times I; by the powers rule it has one positive eigenvalue n):
the end cuts read from block units of a fine cut make the cut range a self-adjoint idempotent holding the unit and the
product; with the cut range actual, the Gram of the product is a positive multiple `r J` (the powers rule,
`ReadWords.gram_eq_smul_range`); read on the carriers it counts (`FineCut.cJCutGram_count`), the block dimensions of
the cell and of the cut being equal (`cellJdB_eq`); when the padded unit has no coordinate all maps of the host pair
are equal and `n = 1`. -/
theorem cJCutGram_count_cellOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) (hJa : (JCR Dm) ∈ (EActC).actual) :
    ∃ n : ℕ, 0 < n ∧ n ≤ q ^ 2 ∧ (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm) := by
  by_cases hY : Detectors.PaddingPresentations.UnitNonempty (QC2)
  swap
  · exact ⟨1, one_pos, Nat.one_le_pow _ _ positive,
      Detectors.PaddingPresentations.eq_of_not_unitNonempty (QC2) hY _ _⟩
  have hpow := cJCutGram_pos_cellOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab hJa
  obtain ⟨r, hr, hG⟩ := hpow
  have hgc := cellJCut_gram_carrier_ofOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab hG hY
  have hcount := c.cJCutGramW_count h.laws h.opens hgc
  obtain ⟨n, hn, e⟩ := hcount
  have hdB : (dBc : ℝ) = c.vacuum.V.dB :=
    cellJdB_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer c
      hv.tt hv.tf hv.ft hv.ff hY
  have hk : cellJk M d ^ 2 = (c.vacuum.k : ℂ) ^ 2 := cellJk_sq_vacuum M d.conjMirror c
  have hJM : (JCM Dm) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) •
      cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm := rfl
  have hs1 := gram_smul (EDagC) (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) ((r : ℝ) : ℂ) _ (JCR Dm) hG
  have hs2 := (congrArg (fun v => (EDagC).adjoint v ≫ v) hJM).trans hs1
  have hs := hs2.trans (congrArg (· • (JCR Dm)) (scaled_gram_scalar hdB hk))
  have hb := FineCut.vacuum_scale_ne M c
  refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, hn, hs.trans (congrArg (fun z : ℂ => z • (JCR Dm)) e)⟩
  rw [h0, Nat.cast_zero] at e
  exact (mul_ne_zero (pow_ne_zero 2 hb) (Complex.ofReal_ne_zero.mpr hr.ne')) e

set_option maxHeartbeats 4000000
/-- **The flat trace of the projection of the cut code is that of `u^* u`**, for a reading `Φu` of the unit pair
`ι ⊗ ι` with the coordinates of the carrier unit pair. -/
theorem cellJCutFrob_trace_unit_ofOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) {n : ℕ} (hn : 0 < n)
    (hL : CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz Dm n)
    {Φu : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (PXo) ⊗ (PXo)}
    (hU : Detectors.PaddingPresentations.ReadsL₂ (UPr) (QC2) ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC))) Φu)
    (hUc : SymPlGH.Evaluation.Frames.Coord.mat Φu = PassedCarrier.mat c.cUnitPair) :
    (BimCat.mat (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz Dm n hn hL).e.hom).trace =
      (BimCat.mat ((EDagC).adjoint (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep
          roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm n hn hL).unit ≫
        (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          h_vv
          lxfer hVe hpe hVz Dm n hn hL).unit).hom).trace := by
  have hu : (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer hVe hpe hVz Dm n hn hL).unit =
      (((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹)) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))
        := by
    show ((Real.sqrt n : ℝ) : ℂ) • (((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))) =
      _
    rw [smul_smul]
  rw [hu]
  by_cases hY : Detectors.PaddingPresentations.UnitNonempty (QC2)
  swap
  · exact congrArg (fun f => (BimCat.mat f.hom).trace)
      (Detectors.PaddingPresentations.eq_of_not_unitNonempty (QC2) hY (JCR Dm)
        ((EDagC).adjoint ((((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹)) •
          ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))) ≫ ((((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 *
          ((dBc : ℝ) : ℂ)⁻¹)) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC))))))
  have hs := cellJ_scale_ne M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer c
  have hgc := cellJCut_gram_carrierOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab hL.gram hs hY
  have htJ := c.cJCutRangeW_trace_of_gram h.laws h.opens hgc
  have rJ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  obtain ⟨ΦJ, hJr, hJc⟩ := rJ
  have huu := Detectors.PaddingPresentations.readsL₂_gram_smul hU
    (((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹))
  have hsc := cellJCut_unit_scalar n ((dBc : ℂ) * cellJk M d ^ 2) (cellJk M d) dBc rfl
  have hn2 := c.cUnitPair_normSq
  have t1 := (congrArg Matrix.trace hJc).trans htJ
  have t2 := (SymPlGH.Evaluation.Frames.Coord.trace_gram_smul Φu
    (((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹))).trans
    (congrArg (fun A => (starRingEnd ℂ) (((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹)) *
      (((Real.sqrt n : ℝ) : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹)) * (Aᴴ * A) () ()) hUc)
  have htr := t1.trans ((congrArg (· * (Fintype.card c.cHost.Y : ℂ) ^ 2) hsc.symm).trans
    ((congrArg (_ * ·) hn2.symm).trans t2.symm))
  exact BimCat.trace_eq_of_readsL₂_free (QC2) hJr huu
    (cellPadLetM_right_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellPadLetH_left_trace M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀)
    (cellPadRank_ne (pair := pair)) (cellPadRank_ne (pair := pair)) htr

set_option maxHeartbeats 200000
set_option maxHeartbeats 1000000 in
/-- **The flat trace of the projection of the comparison code on the cut range at the cell is the flat trace of
`u^* u` for its unit `u`** (Lemma 15.17: the squared norm of the whole unit is the dimension). -/
theorem cellJCutFrob_trace_unitOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) {n : ℕ} (hn : 0 < n)
    (hL : CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz Dm n) :
    (BimCat.mat (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
        hr₀ hw h_vv lxfer hVe hpe hVz Dm n hn hL).e.hom).trace =
      (BimCat.mat ((EDagC).adjoint (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep
          roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm n hn hL).unit ≫
        (cellJCutRangeFrobOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          h_vv
          lxfer hVe hpe hVz Dm n hn hL).unit).hom).trace := by
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hUc := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  exact cellJCutFrob_trace_unit_ofOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab hn hL hU hUc

end SymPlGH.Evaluation.Odd.Record
