module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutPartialTrace
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The positive partial trace of the cut range at the cell for an end-cut map read from an end cut (Lemma 15.17)

Lemma 15.17 (the end cuts), Lemma 15.17.

For an end-cut map `D` of the host letter at the cell read from an end cut `D_w` of a fine cut with the laws of an end
cut opening a carrier map `D_c` (`CellEndCutReadsOf`):

* `cJCutRangeOf_partialTrace_gram_cell`: **the partial trace of the cut range through two host cups is the Gram of
  the product on the cut range applied to the pair of host units**, read from the carriers
  (`FineCut.cJCutRangeW_partialTrace`) through the padding presentations;
* `cJCutRangeOf_partialTrace_cell`: with the laws of the comparison code on the cut range (`CellJCutLawsOf`, Gram
  `n J`), **the partial trace is `n (k⁻² d_B⁻¹)²` times the pair of host units**;
* `cJCutRangeOf_partialTrace_cell_of_readsOf`: the same from the readings of the end cut, of the vacuum and of the
  cable, and the Gram `n J` alone.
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
open scoped Notation.PJ

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.QC2

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "JRaw" Dm:max => cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
  l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.JCR

without_info_trees
open scoped Notation.JCM

without_info_trees
open scoped Notation.JUnitC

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

open SymPlGH.Decision.Spaces.Pair

/-- **At the cell the partial trace of the cut range through two host cups is the Gram of the product on the cut
range applied to the pair of host units** (Lemma 15.17), for an end-cut map read with the coordinates of a carrier map
`D_c` opened by an end cut `D_w` with the laws of an end cut: the cut range is read as the carrier cut range and the
product between the cut ranges as its carrier form. -/
theorem cJCutRangeOf_partialTrace_gram_cell (c : FineCut d.conjMirror) (Dm : (Co) ⟶ (Co))
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost} (hlw : c.vacuum.EndCutLaws Dw)
    (hg : c.Op Dw Dc)
    {ΦJ : (QC2).Xo ⟶ (QC2).Xo} (hJr : Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (JCR Dm) ΦJ)
    (hJc : SymPlGH.Evaluation.Frames.Coord.mat ΦJ = PassedCarrier.mat (c.cJCutRangeW Dc))
    {ΦV : (QC2).Xo ⊗ (QC2).Xo ⟶ (QC2).Xo}
    (hVr : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC2) (QC2)) (QC2) (JRaw Dm)
      ΦV)
    (hVc : SymPlGH.Evaluation.Frames.Coord.mat ΦV =
      PassedCarrier.mat ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc)) :
    pairPartialTrace ((etaC) ≫ (EDagC).adjoint (muC)) (muC) (JCR Dm) =
      ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC))) ≫ (EDagC).adjoint (JRaw Dm) ≫ (JRaw Dm) := by
  have hu := cellHostUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  have hm := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hc := Detectors.PaddingPresentations.readsL₂_comp hu (Detectors.PaddingPresentations.readsL₂_adjoint hm)
  have hz := readsL₂_pairPartialTrace (QCn) (PJ true).left_cancel (PJ true).right_cancel hc hm hJr
  have hU := Detectors.PaddingPresentations.readsL₂_comp
    (readsL₂_leftUnitor_inv (Detectors.PaddingPresentations.unit (PJ true).left_cancel (PJ true).right_cancel)
      (PJ true).left_cancel (PJ true).right_cancel) (Detectors.PaddingPresentations.readsL₂_tensor hu hu)
  have hR := Detectors.PaddingPresentations.readsL₂_comp hU (Detectors.PaddingPresentations.readsL₂_comp
    (Detectors.PaddingPresentations.readsL₂_adjoint hVr) hVr)
  have huc := cellHostUnit_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hmc := cellHostMul_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw c
  have hcar := congrArg PassedCarrier.mat (c.cJCutRangeW_partialTrace hlw hg)
  have hKm := (SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
    ((coord_dagger_mat _).trans (congrArg Matrix.conjTranspose hmc)) huc)
  refine Detectors.PaddingPresentations.readsL₂_unique hz
    (Detectors.PaddingPresentations.readsL₂_coord_congr hR ?_)
  suffices key : ∀ (K : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (QCn).Xo ⊗ (QCn).Xo)
      (Mu : (QCn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo) (E : (QCn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (QCn).Xo)
      (U : 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ (QCn).Xo) (V : ((QCn).Xo ⊗ (QCn).Xo) ⊗ ((QCn).Xo ⊗ (QCn).Xo) ⟶
        (QCn).Xo ⊗ (QCn).Xo),
      SymPlGH.Evaluation.Frames.Coord.mat K = (PassedCarrier.mat c.cHostMul)ᴴ * PassedCarrier.mat c.cHostUnit →
      SymPlGH.Evaluation.Frames.Coord.mat Mu = PassedCarrier.mat c.cHostMul →
      SymPlGH.Evaluation.Frames.Coord.mat E = PassedCarrier.mat (c.cJCutRangeW Dc) →
      SymPlGH.Evaluation.Frames.Coord.mat U = PassedCarrier.mat c.cHostUnit →
      SymPlGH.Evaluation.Frames.Coord.mat V =
        PassedCarrier.mat ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) →
      ((λ_ _).inv ≫ (U ⊗ₘ U)) ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint V ≫ V = pairPartialTrace K Mu E from
    key _ _ _ _ _ hKm hmc hJc huc hVc
  intro K Mu E U V hK hMu hE hU' hV'
  apply SymPlGH.Evaluation.Frames.Coord.hom_ext
  unfold pairPartialTrace at hcar ⊢
  simp only [SymPlGH.Evaluation.Frames.Coord.mat_comp, SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft,
    SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight, SymPlGH.Evaluation.Frames.Coord.mat_tensorHom,
    SymPlGH.Evaluation.Frames.Coord.mat_associator_hom, SymPlGH.Evaluation.Frames.Coord.mat_associator_inv,
    SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv, coord_dagger_mat, hK, hMu, hE, hU', hV']
  simp only [PassedCarrier.mat_comp, PassedCarrier.mat_whiskerLeft, PassedCarrier.mat_whiskerRight,
    PassedCarrier.mat_tensorHom, PassedCarrier.mat_associator_hom, PassedCarrier.mat_associator_inv,
    PassedCarrier.mat_leftUnitor_inv, FineCut.cHostCup, FineCut.cUnitPair, PassedCarrier.mat_adj] at hcar
  exact hcar.symm

set_option maxRecDepth 20000 in
/-- **At the cell the partial trace of the cut range through two host cups is `n t²` times the pair of host units**
(Lemma 15.17), `t = k⁻² d_B⁻¹` the scale of the unit `ι ⊗ ι / d_B` of the cut range (so `n t² = n / (d_B k²)²`), given
the laws of the comparison code on the cut range with Gram `n J`, for an end-cut map read with the coordinates of a
carrier map opened by an end cut with the laws of an end cut. -/
theorem cJCutRangeOf_partialTrace_cell (c : FineCut d.conjMirror) (Dm : (Co) ⟶ (Co)) (n : ℕ)
    (h : CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz Dm n)
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost} (hlw : c.vacuum.EndCutLaws Dw)
    (hg : c.Op Dw Dc)
    {ΦJ : (QC2).Xo ⟶ (QC2).Xo} (hJr : Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (JCR Dm) ΦJ)
    (hJc : SymPlGH.Evaluation.Frames.Coord.mat ΦJ = PassedCarrier.mat (c.cJCutRangeW Dc))
    {ΦV : (QC2).Xo ⊗ (QC2).Xo ⟶ (QC2).Xo}
    (hVr : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC2) (QC2)) (QC2) (JRaw Dm)
      ΦV)
    (hVc : SymPlGH.Evaluation.Frames.Coord.mat ΦV =
      PassedCarrier.mat ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc)) :
    pairPartialTrace ((etaC) ≫ (EDagC).adjoint (muC)) (muC) (JCR Dm) =
      ((n : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹) ^ 2) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC))) := by
  have hst := cellJScale_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer
  have hk : (starRingEnd ℂ) (cellJk M d) = cellJk M d := by
    unfold cellJk
    rw [map_mul, RangeClosure.conj_k, RangeClosure.conj_k]
  have hreal : (starRingEnd ℂ) (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) = ((dBc : ℝ) : ℂ) * cellJk M d ^ 2 := by
    rw [map_mul, map_pow, hk, Complex.conj_ofReal]
  have e := cJCutRangeOf_partialTrace_gram_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c Dm hlw hg hJr hJc hVr hVc
  refine e.trans ?_
  have hgr := h.gram
  have hun := h.unit
  unfold cJCutMulOf at hgr
  unfold cJUnit at hun
  have A : (EDagC).adjoint ((((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (JRaw Dm)) ≫
      ((((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (JRaw Dm)) = (n : ℂ) • (JCR Dm) := by
    convert hgr using 4
  refine gram_unit_smul (EDagC) (JRaw Dm) (JCR Dm) ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)))
    (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹) (n : ℂ) A ?_ hst hreal
  convert hun using 3

set_option maxRecDepth 20000 in
/-- **At the cell the partial trace of the cut range through two host cups is `n / (d_B k²)²` times the pair of host
units** (Lemma 15.17), for an end-cut map read from an end cut of a fine cut (`CellEndCutReadsOf`), with the readings
of the vacuum and of the cable and the Gram `n J` of the product: the readings of the cut range and of the product
between the cut ranges come from the carriers, and the laws of the comparison code from the Gram. -/
theorem cJCutRangeOf_partialTrace_cell_of_readsOf (c : FineCut d.conjMirror) (Dm : (Co) ⟶ (Co))
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) (n : ℕ)
    (hgram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm)) :
    pairPartialTrace ((etaC) ≫ (EDagC).adjoint (muC)) (muC) (JCR Dm) =
      ((n : ℂ) * ((cellJk M d)⁻¹ ^ 2 * ((dBc : ℝ) : ℂ)⁻¹) ^ 2) • ((λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC))) := by
  have aJ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have aV := cellJCutMulRaw_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  obtain ⟨ΦJ, hJr, hJc⟩ := aJ
  obtain ⟨ΦV, hVr, hVc⟩ := aV
  have hL := cellJCutLaws_of_readsGramOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab n hgram
  have e := cJCutRangeOf_partialTrace_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c Dm n hL h.laws h.opens hJr hJc hVr hVc
  exact e

end SymPlGH.Evaluation.Odd.Record
