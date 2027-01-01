module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacJReads
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostReads
public import SymPlGH.Evaluation.Odd.Fine.PresentedLambda
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection onto the crossed commutant of the host of the cell read at the matching cut (Lemma 15.17)

Lemma 15.17 (the loop projection `Λ`, made of the separability tensor, the two actions and the passage; the vacuum
`e = E_t ⊗ E_f` of the host; equations between lifted maps hold when they hold at the matching cut), Lemma 15.16
(the padding).

At the cell of the last pair of slots, with the presentations `PJ t ⊗ PJ f` of the host letter at the matching cut:

* `cellJEta_reads`: the unit of the host is read as the tensor of the columns of ones;
  `cellJVacE_reads`: the vacuum `e` of the host is read as the tensor of the range projections of the readings of
  the letters of the vacuum lifts;
* `cellJVacIncl_reads`: the letters of the two vacuum lifts in the host are read as their coordinate isometries;
* `cellJVacCable_reads`: **the passage of the vacuum through the host is read** as the cable of the readings of the
  four passages of a vacuum lift through a probe; `cellJVacPass_reads`: its conjugate written on the host;
* `cellLambda_eq_shape`, `cellLambda_reads`: **the projection `Λ` onto the crossed commutant is read** as the same
  shape of the readings of its parts (`lambdaShape`); `cellLambda_reads_corner`: the same, from readings of the corner
  values of the four passages of the vacuum lifts through the probes.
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "VEΦ" => cellJVacEΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

without_info_trees
open scoped Notation.VIΦ

without_info_trees
open scoped Notation.MulΦ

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

/-! ### The coordinates of the parts of `Λ` -/

/-- **The unit of the host in the padded coordinates of the matching cut**: the tensor of the columns of ones. -/
abbrev cellJEtaΦ :=
  (λ_ (UPr true).Xo).inv ≫
    ((𝟙 (UPr true).Xo ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord)
        (Y := XoC true) (onesCol (XoC true).ι) ≫ adjC (PX true)) ⊗ₘ
      (𝟙 (UPr false).Xo ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := 𝟙_ SymPlGH.Evaluation.Frames.Coord)
        (Y := XoC false) (onesCol (XoC false).ι) ≫ adjC (PX false)))

/-- **The vacuum of the host in the padded coordinates of the matching cut**: the tensor of the range projections of
the readings of the letters of the two vacuum lifts. -/
abbrev cellJVacEΦ :=
  (adjC ((UVT) ≫ (ρ_ (PJ true).Xo).hom) ≫ ((UVT) ≫ (ρ_ (PJ true).Xo).hom)) ⊗ₘ
    (adjC ((UVF) ≫ (ρ_ (PJ false).Xo).hom) ≫ ((UVF) ≫ (ρ_ (PJ false).Xo).hom))

/-- **The letters of the two vacuum lifts in the host in the padded coordinates**: their coordinate isometries. -/
abbrev cellJVacInclΦ := ((UVT) ≫ (ρ_ (PJ true).Xo).hom) ⊗ₘ ((UVF) ≫ (ρ_ (PJ false).Xo).hom)

/-- **The product of the host in the padded coordinates of the matching cut**: the twist through the mixed exchange of
the fine family, then the coordinate COPY products of the two probes (`cellHostMul_reads`). -/
abbrev cellHostMulΦ :=
  twist (PJ true).Xo (PJ false).Xo
      (SymPlGH.Evaluation.Frames.Coord.ofMat (X := (PJ false).Xo ⊗ (PJ true).Xo) (Y := (PJ true).Xo ⊗ (PJ false).Xo)
        (d.F.exchange false true).exchange) ≫
    ((((PX true) ⊗ₘ (PX true)) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := XoC true ⊗ XoC true) (Y := XoC true)
        (coordinateCopy (C := (XoC true).ι))ᴴ ≫ adjC (PX true)) ⊗ₘ
      (((PX false) ⊗ₘ (PX false)) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := XoC false ⊗ XoC false)
        (Y := XoC false) (coordinateCopy (C := (XoC false).ι))ᴴ ≫ adjC (PX false)))

/-- **The passage of the vacuum through the host in the padded coordinates**, written on the host, from coordinate
passages of the four vacuum lifts through the probes. -/
abbrev cellJVacPassΦ (Rtt : (VPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPt).Xo)
    (Rtf : (VPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPt).Xo)
    (Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo)
    (Rff : (VPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPf).Xo) :=
  (adjC (VIΦ) ▷ (QC).Xo) ≫ passTensorLeftCoord (passCableCoord Rtt Rtf) (passCableCoord Rft Rff) ≫
    ((QC).Xo ◁ (VIΦ))

/-- **The projection onto the crossed commutant in the padded coordinates of the matching cut** (Lemma 15.17), from
coordinate passages of the four vacuum lifts through the probes. -/
abbrev cellLambdaΦ (Rtt : (VPt).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPt).Xo)
    (Rtf : (VPt).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPt).Xo)
    (Rft : (VPf).Xo ⊗ (PJ true).Xo ⟶ (PJ true).Xo ⊗ (VPf).Xo)
    (Rff : (VPf).Xo ⊗ (PJ false).Xo ⟶ (PJ false).Xo ⊗ (VPf).Xo) :=
  lambdaShape (kk) (EtaΦ) (VEΦ) (MulΦ) (adjC (MulΦ))
    (cellJVacPassΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw Rtt Rtf
      Rft Rff)

/-! ### The readings of the parts of `Λ` -/

/-- **The unit of the host is read as the tensor of the columns of ones.** -/
theorem cellJEta_reads : Detectors.PaddingPresentations.ReadsL₂ (UPr true) (QC) (etaC) (EtaΦ) :=
  readsL₂_twistedUnit (PR := PJ true) (PL := PJ false) (PJ true).left_cancel (PJ true).right_cancel
    (cellPadJ_unit_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellPadJ_unit_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)

/-- **The vacuum of the host is read as the tensor of the range projections of the letters of the vacuum lifts.** -/
theorem cellJVacE_reads : Detectors.PaddingPresentations.ReadsL₂ (QC) (QC) (Ev) (VEΦ) :=
  Detectors.PaddingPresentations.readsL₂_tensor
    (cellVacE_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacE_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

/-- **The letters of the two vacuum lifts in the host are read as their coordinate isometries.** -/
theorem cellJVacIncl_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (VPf)) (QC)
      (cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (VIΦ) :=
  Detectors.PaddingPresentations.readsL₂_tensor
    (cellVacIncC_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellVacIncC_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)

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

/-- **The passage of the vacuum through the host is read** by the presentations of the two vacuum lifts and of the
two probes as the cable of the readings of the four passages of a vacuum lift through a probe (Section 15). -/
theorem cellJVacCable_reads :
    Detectors.PaddingPresentations.ReadsL₂
      (Detectors.PaddingPresentations.tensor (Detectors.PaddingPresentations.tensor (VPt) (VPf)) (QC))
      (Detectors.PaddingPresentations.tensor (QC) (Detectors.PaddingPresentations.tensor (VPt) (VPf)))
      (cellJVacCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer).map
      (passTensorLeftCoord (passCableCoord Rtt Rtf) (passCableCoord Rft Rff)) :=
  readsL₂_tensorCable _ _ _ _ htt htf hft hff

/-- **The passage of the vacuum through the host written on the host is read** as the conjugate of the reading of the
cable by the readings of the letters of the vacuum lifts. -/
theorem cellJVacPass_reads :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC) (QC))
      (Detectors.PaddingPresentations.tensor (QC) (QC)) (Vp)
      (cellJVacPassΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw Rtt Rtf
        Rft Rff) :=
  readsL₂_passConj (PR := Detectors.PaddingPresentations.tensor (VPt) (VPf)) (P := QC)
    (cellJVacIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellJVacCable_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer htt htf hft hff)

omit htt htf hft hff in
/-- **The projection onto the crossed commutant has the shape `lambdaShape`** of the unit, the vacuum, the product and
its adjoint, and the passage of the vacuum through the host. -/
theorem cellLambda_eq_shape :
    Lam = lambdaShape (kk) (etaC) (Ev) (muC) ((EDagC).adjoint (muC)) (Vp) := rfl

/-- **The projection `Λ` onto the crossed commutant of the host is read** by the presentations of the host letter at
the matching cut (Lemma 15.17): as the same shape of the readings of the unit, of the vacuum, of the
product and its adjoint, and of the passage of the vacuum, from readings of the four passages of a vacuum lift
through a probe. -/
theorem cellLambda_reads :
    Detectors.PaddingPresentations.ReadsL₂ (QC) (QC) (Lam)
      (cellLambdaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw Rtt Rtf
        Rft Rff) :=
  (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (QC) (QC) φ
      (cellLambdaΦ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw Rtt Rtf
        Rft Rff))
    (cellLambda_eq_shape M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz)).mpr
  (readsL₂_lambdaShape (QC) (kk)
    (cellJEta_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)
    (cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw)
    (cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)
    (Detectors.PaddingPresentations.readsL₂_adjoint (cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw hVe hpe hVz))
    (cellJVacPass_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer htt htf hft hff))

end Passages

end SymPlGH.Evaluation.Odd.Record
