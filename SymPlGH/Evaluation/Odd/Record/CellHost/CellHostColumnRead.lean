module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostColumn
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The block dimension of the host of the cell read at a fine cut (Section 15)

Lemma 15.17 (`m (1 ⊗ Z) m^* = d_B⁻¹ 1_B`), Section 15.

* `cellVacCable_reads_conj`, `cellHostNSelf_reads`: the self-passage of the host of the cell is read as the compressed
  cable of the readings of the passages of the vacuum lifts through the probes;
* `cellHostNColumn_reads`: the centre column of the host of the cell is read as the column of the readings;
* `cellJdB_eq`: **the block dimension of the cell is that of the vacuum of a fine cut of the conjugate-mirror datum**,
  when the padded unit has a coordinate (`FineCut.vacuum_dB_unique`).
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
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.Fix_cellJ

without_info_trees
open scoped Notation.Vac

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped Notation.HostN

without_info_trees
open scoped Notation.HostR

without_info_trees
open scoped Notation.dBc

without_info_trees
open scoped Notation.Hh

without_info_trees
open scoped Notation.VQ

without_info_trees
open scoped Notation.PMul

without_info_trees
open scoped Notation.PUn

without_info_trees
open scoped Notation.Strand

without_info_trees
open scoped Notation.kV

without_info_trees
open scoped Notation.kV'

without_info_trees
open scoped Notation.VIn

without_info_trees
open scoped Notation.VCab

without_info_trees
open scoped Notation.NatC

without_info_trees
open scoped Notation.PMulC

without_info_trees
open scoped Notation.PUnC

without_info_trees
open scoped Notation.MulX

without_info_trees
open scoped Notation.UnX

without_info_trees
open scoped Notation.incT

without_info_trees
open scoped Notation.incF

without_info_trees
open scoped Notation.VIΦ

without_info_trees
open scoped Notation.VIr

without_info_trees
open scoped Notation.RR_2

without_info_trees
open scoped Notation.CXc

without_info_trees
open scoped Notation.uV

without_info_trees
open scoped Notation.EV

without_info_trees
open scoped Notation.isoT

without_info_trees
open scoped Notation.isoF

without_info_trees
open scoped Notation.MXV

without_info_trees
open scoped Notation.SXV

without_info_trees
open scoped Notation.ΦMV

without_info_trees
open scoped Notation.ΦUV

without_info_trees
open scoped Notation.ΦSV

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

section Passages

without_info_trees
variable {Rtt : (VPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPt).Xo}
  {Rtf : (VPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPt).Xo}
  {Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo}
  {Rff : (VPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPf).Xo}
  (htt : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ true))
    (Detectors.PaddingPresentations.tensor (PJ true) (VPt)) ((VFam).letters true (.inr (.inl true))).map Rtt)
  (htf : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ false))
    (Detectors.PaddingPresentations.tensor (PJ false) (VPt)) ((VFam).letters true (.inr (.inl false))).map Rtf)
  (hft : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ true))
    (Detectors.PaddingPresentations.tensor (PJ true) (VPf)) ((VFam).letters false (.inr (.inl true))).map Rft)
  (hff : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ false))
    (Detectors.PaddingPresentations.tensor (PJ false) (VPf)) ((VFam).letters false (.inr (.inl false))).map Rff)

include htt htf hft hff

/-- **The self-passage of the host of the cell is read** as the cable of the readings of the four passages of a vacuum
lift through a probe, compressed by the readings of the letters of the lifts. -/
theorem cellHostNSelf_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VQ) (VQ))
      (Detectors.PaddingPresentations.tensor (VQ) (VQ)) (HostN).self.map.hom
      (((VQ).Xo ◁ (VIΦ)) ≫ passTensorLeftCoord (passCableCoord Rtt Rtf) (passCableCoord Rft Rff) ≫
        (adjC (VIΦ) ▷ (VQ).Xo)) :=
  Fine.readsL₂_of_eq_compress (VIr)
    (cellJVacCable_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer htt htf hft hff)
    (cellHostNSelf_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)

/-- **The centre column of the host of the cell is read** as the centre column of the readings of its product, unit
and self-passage. -/
theorem cellHostNColumn_reads :
    Detectors.PaddingPresentations.ReadsL₂ (VQ) (VQ)
      (Fine.centreColumn (EDagC) (HostN).mul.hom (HostN).unit.hom (HostN).self.map.hom)
      (Fine.centreColumn SymPlGH.Evaluation.Frames.Coord.dagger
        ((kV) • (Fine.twist (VPt).Xo (VPf).Xo (((VPf).Xo ◁ (uT)) ≫ Rft ≫ (adjC (uT) ▷ (VPf).Xo)) ≫
          ((((uT) ⊗ₘ (uT)) ≫ (MulX true) ≫ adjC (uT)) ⊗ₘ (((uF) ⊗ₘ (uF)) ≫ (MulX false) ≫ adjC (uF)))))
        ((kV') • ((λ_ (UPr true).Xo).inv ≫ (((UnX true) ≫ adjC (uT)) ⊗ₘ ((UnX false) ≫ adjC (uF)))))
        (((VQ).Xo ◁ (VIΦ)) ≫ passTensorLeftCoord (passCableCoord Rtt Rtf) (passCableCoord Rft Rff) ≫
          (adjC (VIΦ) ▷ (VQ).Xo))) :=
  Fine.readsL₂_centreColumn (VQ)
    (cellHostNMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hft)
    (cellHostNUnit_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (cellHostNSelf_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer htt htf hft hff)

end Passages

/-- **The block dimension of the host of the cell is that of the vacuum of a fine cut of the conjugate-mirror datum**
(Lemma 15.17), when the passages of the vacuum lifts through the probes are read as the compressed
exchanges of the datum and the padded unit has a coordinate: the centre column `d_B⁻¹` of the cell is read as
`(s_R s_L)² X₀` on the carriers, which determines `d_B` (`FineCut.vacuum_dB_unique`). -/
theorem cellJdB_eq (c : Fine.FineCut d.conjMirror)
    (htt : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (VPt)) ((VFam).letters true (.inr (.inl true))).map
      (RR true true (uT)))
    (htf : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (VPt)) ((VFam).letters true (.inr (.inl false))).map
      (RR true false (uT)))
    (hft : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ true))
      (Detectors.PaddingPresentations.tensor (PJ true) (VPf)) ((VFam).letters false (.inr (.inl true))).map
      (RR false true (uF)))
    (hff : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ false))
      (Detectors.PaddingPresentations.tensor (PJ false) (VPf)) ((VFam).letters false (.inr (.inl false))).map
      (RR false false (uF)))
    (hY : Detectors.PaddingPresentations.UnitNonempty (VQ)) :
    (dBc : ℝ) = c.vacuum.V.dB := by
  have hr := cellHostNColumn_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer htt htf hft hff
  have h1 := Detectors.PaddingPresentations.readsL₂_smul ((((dBc : ℝ) : ℂ))⁻¹)
    (Detectors.PaddingPresentations.readsL₂_id (VQ))
  have e := Detectors.PaddingPresentations.readsL₂_coord_eq_of_eq hr h1
    (cellHostColumn_hom M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) hY
  have hc := cellHostColumn_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c
  have hc' := ((((congrArg (fun z => adjC (uV) ≫ z ≫ (uV)) e).symm.trans hc).symm.trans
    (Fine.comp_smul_comp _ _ _ _)).trans (congrArg (fun z => (((dBc : ℝ) : ℂ))⁻¹ • z)
      ((congrArg (adjC (uV) ≫ ·) (Category.id_comp (uV))).trans
        (cellVacEV_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
          hw)))).symm
  exact c.vacuum_dB_unique (PassedCarrier.hom_ext (congrArg SymPlGH.Evaluation.Frames.Coord.mat hc'))

end SymPlGH.Evaluation.Odd.Record
