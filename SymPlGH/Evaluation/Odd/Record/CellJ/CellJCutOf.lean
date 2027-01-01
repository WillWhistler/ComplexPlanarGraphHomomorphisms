module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutFrobenius
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutReduce
public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutOf
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code on the range cut by an end-cut map at the cell (Lemma 15.17)

Lemma 15.17 (the position conditions use the copied uniform control of Z on the two sides
of each letter with the actions of B; the ordinary end cuts select its diagonal part), Lemma 15.17.

The range of the comparison code, its product and its laws depend on the block units only through the end cut of the
host letter. For any end-cut map `D` of the host letter at the cell:

* `cJCutRangeYOf`, `cJCutRangeOf`, `cJCutMulRawOf`, `cJCutMulOf`, `CellJCutLawsOf`, `cellJCutRangeFrobOf`: the range
  `(D ⊗ D) J′` compressed to `X_t ⊗ X_f`, the product between the cut ranges, the laws and the range Frobenius
  algebra; at `D = Σ_i (k L_(p_i)) (k R_(p_i))` they are `cJCutRange p`, …;
* `CellEndCutReadsOf`: an end cut of a fine cut with the laws of an end cut (`EndCutLaws`) opening a carrier map,
  and a reading of `D` with the coordinates of that carrier map;
* **the end-cut facts and the laws of the comparison code from the readings** (`cellEndCut_idemOf`, …,
  `cellJCutLaws_of_readsOf`, `cellJCutMul_frobeniusOf`, `cellJCutLaws_of_readsGramOf`), as for the end cut by block
  units at the cell.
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

/-- **An end-cut map of the host read from an end cut of a fine cut** (Lemma 15.17): an end cut `D_w` of the
host of the fine cut with the laws of an end cut (`EndCutLaws`), opening a carrier map `D_c`, and a reading of `D`
with the coordinates of `D_c`. -/
structure CellEndCutReadsOf (c : FineCut d.conjMirror) (Dm : (Co) ⟶ (Co))
    (Dw : c.strands.hostObj ⟶ c.strands.hostObj) (Dc : c.cHost ⟶ c.cHost) : Prop where
  laws : c.vacuum.EndCutLaws Dw
  opens : c.Op Dw Dc
  read : ∃ ΦD : (PXo) ⟶ (PXo), Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) Dm ΦD ∧
    SymPlGH.Evaluation.Frames.Coord.mat ΦD = PassedCarrier.mat Dc

/-- **The range of the comparison code on `X_t ⊗ X_f`** (Lemma 15.17): the end cuts on both host letters after the range
before the end cuts, compressed by the inclusion of `X_t ⊗ X_f`. -/
def cJCutRangeYOf (Dm : (Co) ⟶ (Co)) :
    ((PLift) true).range ⊗ ((PLift) false).range ⟶ ((PLift) true).range ⊗ ((PLift) false).range :=
  (Incl) ≫ ((Dm ⊗ₘ Dm) ≫ (Rg)) ≫ (EDagC).adjoint (Incl)

/-- **The range of the comparison code on the pair of host letters** (Lemma 15.17): the range on `X_t ⊗ X_f`
conjugated by its inclusion. -/
def cJCutRangeOf (Dm : (Co) ⟶ (Co)) : (Co) ⊗ (Co) ⟶ (Co) ⊗ (Co) :=
  (EDagC).adjoint (Incl) ≫ cJCutRangeYOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm ≫ (Incl)

/-- **The range is fixed by the projection onto `X_t ⊗ X_f` on the right.** -/
theorem cJCutRange_incl_rightOf (Dm : (Co) ⟶ (Co)) :
    cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm ≫ (EDagC).adjoint (Incl) ≫ (Incl) =
      cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm :=
  conj_isometry_right (cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz) _

/-- **The range is fixed by the projection onto `X_t ⊗ X_f` on the left.** -/
theorem cJCutRange_incl_leftOf (Dm : (Co) ⟶ (Co)) :
    (EDagC).adjoint (Incl) ≫ (Incl) ≫ cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm =
      cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm :=
  conj_isometry_left (cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw hVe hpe hVz) _

/-- **The product before scaling between the cut ranges** (Lemma 15.17). -/
def cJCutMulRawOf (Dm : (Co) ⟶ (Co)) : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz Dm ⊗ₘ cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw h_vv lxfer hVe hpe hVz Dm) ≫
    cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz ≫
    cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe
      hpe hVz Dm



/-- **The product of the comparison code between the cut ranges** (Lemma 15.17), with `ν = d_B^(1/2) k m` on each
factor: `d_B k²` times the product before scaling. -/
def cJCutMulOf (Dm : (Co) ⟶ (Co)) : ((Co) ⊗ (Co)) ⊗ ((Co) ⊗ (Co)) ⟶ (Co) ⊗ (Co) :=
  (((dBc) : ℂ) * cellJk M d ^ 2) • cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm



/-- **The laws of the comparison code on the cut range** (Lemma 15.17): the cut range is a self-adjoint idempotent
holding the product and the unit `ι ⊗ ι / d_B`; the product is associative with the unit as a two-sided unit on the
range, has Gram `v^* v = n J` and satisfies the Frobenius identity. -/
structure CellJCutLawsOf (Dm : (Co) ⟶ (Co)) (n : ℕ) : Prop where
  idem : (JCR Dm) ≫ (JCR Dm) = (JCR Dm)
  adj : (EDagC).adjoint (JCR Dm) = (JCR Dm)
  supp : ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (JCM Dm) ≫ (JCR Dm) = (JCM Dm)
  unit : (JUnitC) ≫ (JCR Dm) = (JUnitC)
  assoc : ((JCM Dm) ▷ ((Co) ⊗ (Co))) ≫ (JCM Dm) =
    (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).hom ≫ (((Co) ⊗ (Co)) ◁ (JCM Dm)) ≫ (JCM Dm)
  unit_mul : (λ_ ((Co) ⊗ (Co))).inv ≫ ((JUnitC) ▷ ((Co) ⊗ (Co))) ≫ (JCM Dm) = (JCR Dm)
  mul_unit : (ρ_ ((Co) ⊗ (Co))).inv ≫ (((Co) ⊗ (Co)) ◁ (JUnitC)) ≫ (JCM Dm) = (JCR Dm)
  gram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm)
  frob : (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JCM Dm)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
    ((JCM Dm) ▷ ((Co) ⊗ (Co))) = (JCM Dm) ≫ (EDagC).adjoint (JCM Dm)

/-- **The comparison code at the cell on the cut range as a range Frobenius algebra** (Lemma 15.17): the cut range, the
product `v / n^(1/2)` and the unit `n^(1/2) ι ⊗ ι / d_B`. -/
def cellJCutRangeFrobOf (Dm : (Co) ⟶ (Co)) (n : ℕ) (hn : 0 < n)
    (h : CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz Dm n) : Structure.RangeFrobenius (EDagC) ((Co) ⊗ (Co)) :=
  Structure.RangeFrobenius.ofGram (EDagC) (JCR Dm) (JCM Dm) (JUnitC) n hn h.idem h.adj h.supp h.unit h.assoc h.unit_mul
    h.mul_unit h.gram h.frob



/-- **The cut range is the end cuts after `J′`** when the end cuts commute with the projection onto `X_t ⊗ X_f`. -/
theorem cJCutRange_eqOf (Dm : (Co) ⟶ (Co))
    (hPQ : ((EDagC).adjoint (Incl) ≫ (Incl)) ≫ (Dm ⊗ₘ Dm) =
      (Dm ⊗ₘ Dm) ≫ (EDagC).adjoint (Incl) ≫ (Incl)) :
    (JCR Dm) = (Dm ⊗ₘ Dm) ≫ (Rg) := by
  have hiso := cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have a := Structure.conj_cut_eq (Dg := EDagC) (Incl) hiso
    (cJRangeY M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz) (Dm ⊗ₘ Dm) hPQ
  exact a

set_option maxHeartbeats 430000 in
set_option maxRecDepth 8000 in
/-- **The laws of the comparison code on the cut range from the laws of `J′` and the end cut facts** (Lemma 15.17):
the end cuts on the pair are a self-adjoint idempotent commuting with `J′` and with the projection onto `X_t ⊗ X_f`
and fixing the unit, and the cut range is closed under the product (Lemma 15.17: so the product restricts to J); with
the Gram `v^* v = n J` and the Frobenius identity on the cut range these are the laws `CellJCutLaws`. -/
theorem cellJCutLaws_ofOf (Dm : (Co) ⟶ (Co)) (n : ℕ)
    (hJ' : CellJPrimeLaws M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz)
    (hPP : (Dm ⊗ₘ Dm) ≫ (Dm ⊗ₘ Dm) = (Dm ⊗ₘ Dm))
    (hPa : (EDagC).adjoint (Dm ⊗ₘ Dm) = (Dm ⊗ₘ Dm))
    (hPe : (Dm ⊗ₘ Dm) ≫ (Rg) = (Rg) ≫ (Dm ⊗ₘ Dm))
    (hPQ : ((EDagC).adjoint (Incl) ≫ (Incl)) ≫ (Dm ⊗ₘ Dm) =
      (Dm ⊗ₘ Dm) ≫ (EDagC).adjoint (Incl) ≫ (Incl))
    (huP : (JUnitC) ≫ (Dm ⊗ₘ Dm) = (JUnitC))
    (hclose : ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (JCR Dm) = ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (Rg))
    (hgram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm))
    (hfrob : (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JCM Dm)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((JCM Dm) ▷ ((Co) ⊗ (Co))) = (JCM Dm) ≫ (EDagC).adjoint (JCM Dm)) :
    CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz Dm n := by
  have hJ := cJCutRange_eqOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz Dm hPQ
  have hidem := Structure.cut_idem hJ hJ'.idem hPP hPe
  have hadj := Structure.cut_adj (Dg := EDagC) hJ hJ'.adj hPa hPe
  have hunit := Structure.cut_unit hJ hJ'.unit huP
  have hMc : (JCM Dm) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (JCR Dm)) := rfl
  have hMd : (JMulC) = (((dBc : ℝ) : ℂ) * cellJk M d ^ 2) • (((Rg) ⊗ₘ (Rg)) ≫ (RawC) ≫ (Rg)) := rfl
  have hassoc := Structure.cutMul_assoc' hMc hMd hJ hJ'.idem hPP hPe hclose hJ'.assoc
  have hul := Structure.cutMul_unit_left' hMc hMd hJ hJ'.idem hPP hPe hclose hunit hJ'.unit_mul
  have hur := Structure.cutMul_unit_right' hMc hMd hJ hJ'.idem hPP hPe hclose hunit hJ'.mul_unit
  have hsupp := Structure.cutMul_supp' hMc hidem
  exact ⟨hidem, hadj, hsupp, hunit, hassoc, hul, hur, hgram, hfrob⟩


/-! ### The end-cut facts at the cell -/

section Facts

without_info_trees
variable (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)} {Dw : c.strands.hostObj ⟶ c.strands.hostObj}
  {Dc : c.cHost ⟶ c.cHost}
  (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
    Dm Dw Dc)
include h

/-- **The end cut at the cell is idempotent.** -/
theorem cellEndCut_idemOf : Dm ≫ Dm = Dm := by
  obtain ⟨ΦD, hr, hc⟩ := h.read
  have hpj := c.cEndCutW_proj h.laws h.opens
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hr hr) hr
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hc hc)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hpj.1)).trans hc.symm))

/-- **The end cuts on both host letters are idempotent** (`hPP`). -/
theorem cellEndCutPair_idemOf : (Dm ⊗ₘ Dm) ≫ (Dm ⊗ₘ Dm) = (Dm ⊗ₘ Dm) := by
  have e := cellEndCut_idemOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c h
  exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (fun a b => a ⊗ₘ b) e e)

set_option maxHeartbeats 1580000 in
/-- **The end cuts on both host letters are self-adjoint** (`hPa`). -/
theorem cellEndCutPair_adjointOf : (EDagC).adjoint (Dm ⊗ₘ Dm) = (Dm ⊗ₘ Dm) := by
  obtain ⟨ΦD, hr, hc⟩ := h.read
  have hpj := c.cEndCutW_proj h.laws h.opens
  have hadj : (PassedCarrier.mat (Dc))ᴴ = PassedCarrier.mat (Dc) :=
    congrArg PassedCarrier.mat hpj.2
  have hA : (SymPlGH.Evaluation.Frames.Coord.mat ΦD)ᴴ = SymPlGH.Evaluation.Frames.Coord.mat ΦD :=
    (congrArg Matrix.conjTranspose hc).trans (hadj.trans hc.symm)
  have hDD := Detectors.PaddingPresentations.readsL₂_tensor hr hr
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_adjoint hDD) hDD
    ((Matrix.conjTranspose_kronecker _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hA hA))

set_option maxHeartbeats 790000 in
/-- The reading of the end cuts on both letters is the coordinate image of the carrier end cuts on both letters. -/
theorem cellEndCutPair_readsOf :
    ∃ ΦD : (PXo) ⟶ (PXo), Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (Dm ⊗ₘ Dm) (ΦD ⊗ₘ ΦD) ∧
      SymPlGH.Evaluation.Frames.Coord.mat (ΦD ⊗ₘ ΦD) = PassedCarrier.mat (Dc ⊗ₘ Dc) := by
  obtain ⟨ΦD, hr, hc⟩ := h.read
  exact ⟨ΦD, Detectors.PaddingPresentations.readsL₂_tensor hr hr,
    (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hc hc).trans
      (PassedCarrier.mat_tensorHom _ _).symm)⟩

set_option maxHeartbeats 500000 in
/-- **The end cuts on both letters commute with the range `J′`** (`hPe`; Lemma 15.17). -/
theorem cellEndCutPair_range_commOf
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    (Dm ⊗ₘ Dm) ≫ (Rg) = (Rg) ≫ (Dm ⊗ₘ Dm) := by
  obtain ⟨ΦD, hDD, hdd⟩ := cellEndCutPair_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots
    d l₀ hl₀ r₀ hr₀ hw c h
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz (hLr hv)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c (hLc c)
  have hcomm := c.cEndCutPairW_comm h.laws h.opens
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hDD hR)
    (Detectors.PaddingPresentations.readsL₂_comp hR hDD)
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hdd)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hcomm)).trans
        ((PassedCarrier.mat_comp _ _).trans ((congrArg₂ HMul.hMul hdd hjW).symm.trans
          (SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).symm))))

set_option maxHeartbeats 2550000 in
/-- **The end cuts on both letters commute with the projection onto `X_t ⊗ X_f`** (`hPQ`): read as the total-zero
projection of the carriers. -/
theorem cellEndCutPair_incl_commOf :
    ((EDagC).adjoint (Incl) ≫ (Incl)) ≫ (Dm ⊗ₘ Dm) = (Dm ⊗ₘ Dm) ≫ (EDagC).adjoint (Incl) ≫ (Incl) := by
  obtain ⟨ΦD, hDD, hdd⟩ := cellEndCutPair_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots
    d l₀ hl₀ r₀ hr₀ hw c h
  have hI := cellJIncl_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hII := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_adjoint hI) hI
  have h0 := cellT0_coord_conj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hcomm := c.cEndCutPairW_totalZero_comm h.laws h.opens
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hII hDD)
    (Detectors.PaddingPresentations.readsL₂_comp hDD hII)
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hdd h0)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hcomm.symm)).trans
        ((PassedCarrier.mat_comp _ _).trans ((congrArg₂ HMul.hMul h0 hdd).symm.trans
          (SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).symm))))

set_option maxHeartbeats 940000 in
/-- **The end cuts on both letters fix the unit of the comparison code** (`huP`). -/
theorem cellJUnit_endCutPairOf : (JUnitC) ≫ (Dm ⊗ₘ Dm) = (JUnitC) := by
  obtain ⟨ΦD, hDD, hdd⟩ := cellEndCutPair_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots
    d l₀ hl₀ r₀ hr₀ hw c h
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hu := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hfix := c.cUnitPairW_endCutPair h.laws h.opens
  have hraw := readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hU hDD) hU
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hdd hu)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hfix)).trans hu.symm))
  delta cJUnit
  rw [Linear.smul_comp]
  exact congrArg (fun f => _ • f) hraw

end Facts

set_option maxHeartbeats 2180000 in
/-- **The cut range is closed under the product at the cell** (`hclose`; Lemma 15.17: so the product restricts to J),
read from the carriers of the fine cut, with the end cut passing the crossings. -/
theorem cellJCutRange_closeOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (JCR Dm) = ((JCR Dm) ⊗ₘ (JCR Dm)) ≫ (RawC) ≫ (Rg) := by
  obtain ⟨T, hT, hTc⟩ := hcab
  have hJ := cJCutRange_eqOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz Dm (cellEndCutPair_incl_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep
      roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz c h)
  obtain ⟨ΦD, hDD, hdd⟩ := cellEndCutPair_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots
    d l₀ hl₀ r₀ hr₀ hw c h
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz (hLr hv)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c (hLc c)
  have hJr := Detectors.PaddingPresentations.readsL₂_comp hDD hR
  have hJc := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hdd)).trans
    (PassedCarrier.mat_comp (Dc ⊗ₘ Dc) c.cJRange).symm
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hMc := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft c hTc
  have hX0 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hJr hJr) hM
  have hX0c := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hMc
    ((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hJc hJc).trans
      (PassedCarrier.mat_tensorHom (c.cJCutRangeW Dc) (c.cJCutRangeW Dc)).symm)))).trans
    (PassedCarrier.mat_comp (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) c.cPairMulRawT).symm
  have hlaw := c.cJCutRangeW_close h.laws h.opens
  have e := readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hX0 hJr)
    (Detectors.PaddingPresentations.readsL₂_comp hX0 hR)
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hJc hX0c)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hlaw)).trans
        ((PassedCarrier.mat_comp _ _).trans ((congrArg₂ HMul.hMul hjW hX0c).symm.trans
          (SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).symm))))
  have e' := (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))
  rw [hJ]
  exact e'

set_option maxHeartbeats 1170000 in
/-- **The cut range at the cell is read with the coordinates of the carrier cut range** (`hJr`, `hJc`). -/
theorem cellJCutRange_readsOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    ∃ ΦJ : (PXo) ⊗ (PXo) ⟶ (PXo) ⊗ (PXo), Detectors.PaddingPresentations.ReadsL₂ (QC2) (QC2) (JCR Dm) ΦJ ∧
      SymPlGH.Evaluation.Frames.Coord.mat ΦJ = PassedCarrier.mat (c.cJCutRangeW Dc) := by
  have hJ := cJCutRange_eqOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz Dm (cellEndCutPair_incl_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep
      roots d l₀ hl₀ r₀ hr₀ hw hVe hpe hVz c h)
  obtain ⟨ΦD, hDD, hdd⟩ := cellEndCutPair_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots
    d l₀ hl₀ r₀ hr₀ hw c h
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz (hLr hv)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c (hLc c)
  rw [hJ]
  exact ⟨_, Detectors.PaddingPresentations.readsL₂_comp hDD hR,
    ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hdd)).trans
      (PassedCarrier.mat_comp (Dc ⊗ₘ Dc) c.cJRange).symm⟩

set_option maxHeartbeats 1040000 in
/-- **The product between the cut ranges at the cell is read with the coordinates of the carrier product between
the cut ranges** (`hVr`, `hVc`). -/
theorem cellJCutMulRaw_readsOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    ∃ ΦV : ((PXo) ⊗ (PXo)) ⊗ ((PXo) ⊗ (PXo)) ⟶ (PXo) ⊗ (PXo),
      Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (QC2) (QC2)) (QC2)
        (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
          lxfer hVe hpe hVz Dm) ΦV ∧
      SymPlGH.Evaluation.Frames.Coord.mat ΦV =
        PassedCarrier.mat ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc) := by
  obtain ⟨T, hT, hTc⟩ := hcab
  obtain ⟨ΦJ, hJr, hJc⟩ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hMc := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft c hTc
  have hb : (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRawT ≫ c.cJCutRangeW Dc =
      (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc := by
    rw [← Category.assoc, c.cJCutRangeW_pairMulRawT, Category.assoc]
  have hJJ := (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hJc hJc).trans
      (PassedCarrier.mat_tensorHom (c.cJCutRangeW Dc) (c.cJCutRangeW Dc)).symm)
  have hMJ := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hJc hMc)).trans
    (PassedCarrier.mat_comp c.cPairMulRawT (c.cJCutRangeW Dc)).symm
  refine ⟨_, Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hJr hJr)
    (Detectors.PaddingPresentations.readsL₂_comp hM hJr), ?_⟩
  exact (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hMJ hJJ)).trans
    (PassedCarrier.mat_comp (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) (c.cPairMulRawT ≫ c.cJCutRangeW Dc)).symm).trans
    (congrArg PassedCarrier.mat hb)

/-- **The laws of the comparison code on the cut range from the readings at the cell** (Lemma 15.17): the laws of
`J′` from a fine cut, the end cuts read from block units of the fine cut passing the crossings, the Gram and the
Frobenius identity on the cut range. -/
theorem cellJCutLaws_of_readsOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) (n : ℕ)
    (hgram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm))
    (hfrob : (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JCM Dm)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((JCM Dm) ▷ ((Co) ⊗ (Co))) = (JCM Dm) ≫ (EDagC).adjoint (JCM Dm)) :
    CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz Dm n :=
  cellJCutLaws_ofOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
    hVe hpe hVz Dm n
    (cellJPrimeLaws_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c hv hcab)
    (cellEndCutPair_idemOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c h)
    (cellEndCutPair_adjointOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw c h)
    (cellEndCutPair_range_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
      hw h_vv lxfer hVe hpe hVz c h hv)
    (cellEndCutPair_incl_commOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw
      hVe hpe hVz c h)
    (cellJUnit_endCutPairOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer c h)
    (cellJCutRange_closeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv
      lxfer hVe hpe hVz c h hv hcab)
    hgram hfrob



/-- **The product between the cut ranges at the cell satisfies the Frobenius identity** (Lemma 15.17), read from
the identity on the carriers of a fine cut. -/
theorem cellJCutMulRaw_frobeniusOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer
        hVe hpe hVz Dm) ▷ ((Co) ⊗ (Co))) =
    (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm) ≫ (EDagC).adjoint (cJCutMulRawOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm) := by
  have aJ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  have aV := cellJCutMulRaw_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
    roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  obtain ⟨ΦJ, -, hJc⟩ := aJ
  obtain ⟨ΦV, hVr, hVc⟩ := aV
  have pj := c.cJCutRangeW_proj h.laws h.opens
  have hFc := c.cJCutRangeW_frobenius h.laws h.opens
  have hinC : (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫
      c.cJCutRangeW Dc) = (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc := by
    rw [← Category.assoc, tensorHom_comp_tensorHom, pj.1]
  have idem : ΦJ ≫ ΦJ = ΦJ := SymPlGH.Evaluation.Frames.Coord.hom_ext
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hJc hJc)).trans
      ((PassedCarrier.mat_comp _ _).symm.trans ((congrArg PassedCarrier.mat pj.1).trans hJc.symm)))
  have hJa : SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦJ = ΦJ := SymPlGH.Evaluation.Frames.Coord.hom_ext
    ((congrArg Matrix.conjTranspose hJc).trans ((congrArg PassedCarrier.mat pj.2).trans hJc.symm))
  have hJJ := (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom ΦJ ΦJ).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hJc hJc).trans
      (PassedCarrier.mat_tensorHom (c.cJCutRangeW Dc) (c.cJCutRangeW Dc)).symm)
  have hin : (ΦJ ⊗ₘ ΦJ) ≫ ΦV = ΦV := SymPlGH.Evaluation.Frames.Coord.hom_ext
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hVc hJJ)).trans
      ((PassedCarrier.mat_comp _ _).symm.trans ((congrArg PassedCarrier.mat hinC).trans hVc.symm)))
  have hVa : (SymPlGH.Evaluation.Frames.Coord.mat ΦV)ᴴ = (PassedCarrier.mat ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫
      c.cPairMulRaw ≫ c.cJCutRangeW Dc))ᴴ := congrArg Matrix.conjTranspose hVc
  have t1 := (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom ΦJ
    (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint ΦV)).trans ((congrArg₂ (fun a b => a ⊗ₖ b) hJc hVa).trans
      (PassedCarrier.mat_tensorHom (c.cJCutRangeW Dc) (PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫
        c.cPairMulRaw ≫ c.cJCutRangeW Dc))).symm)
  have t2 := (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom ΦJ (ΦJ ⊗ₘ ΦJ)).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hJc hJJ).trans
      (PassedCarrier.mat_tensorHom (c.cJCutRangeW Dc) (c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc)).symm)
  have t3 := (SymPlGH.Evaluation.Frames.Coord.mat_associator_inv (PXo ⊗ PXo) (PXo ⊗ PXo) (PXo ⊗ PXo)).trans
    (PassedCarrier.mat_associator_inv (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).symm
  have t4 := (SymPlGH.Evaluation.Frames.Coord.mat_tensorHom ΦV ΦJ).trans
    ((congrArg₂ (fun a b => a ⊗ₖ b) hVc hJc).trans
      (PassedCarrier.mat_tensorHom ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc)
        (c.cJCutRangeW Dc)).symm)
  have t23 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul t3 t2)).trans
    (PassedCarrier.mat_comp _ _).symm
  have t234 := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul t4 t23)).trans
    (PassedCarrier.mat_comp _ _).symm
  have eL := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul t234 t1)).trans
    (PassedCarrier.mat_comp _ _).symm
  have eR := ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hVa hVc)).trans
    (PassedCarrier.mat_comp ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc)
      (PassedCarrier.adj ((c.cJCutRangeW Dc ⊗ₘ c.cJCutRangeW Dc) ≫ c.cPairMulRaw ≫ c.cJCutRangeW Dc))).symm
  have hF := SymPlGH.Evaluation.Frames.Coord.hom_ext (eL.trans ((congrArg PassedCarrier.mat hFc).trans eR.symm))
  exact Structure.frobenius_plain_of_reads hVr idem hJa hin hF

set_option maxRecDepth 20000 in
set_option maxHeartbeats 210000 in
/-- **The product of the comparison code on the cut range at the cell satisfies the Frobenius identity**
(`hfrob`; Lemma 15.17): the identity of the product between the cut ranges, the scale `d_B k²` passing through. -/
theorem cellJCutMul_frobeniusOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) :
    (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JCM Dm)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((JCM Dm) ▷ ((Co) ⊗ (Co))) = (JCM Dm) ≫ (EDagC).adjoint (JCM Dm) := by
  have r := cellJCutMulRaw_frobeniusOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv hcab
  unfold cJCutMulOf
  exact Structure.frobenius_plain_smul _ rfl r

/-- **The laws of the comparison code on the cut range from the readings at the cell and the Gram** (Lemma 15.17):
the Frobenius identity is read from the carriers. -/
theorem cellJCutLaws_of_readsGramOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c) (n : ℕ)
    (hgram : (EDagC).adjoint (JCM Dm) ≫ (JCM Dm) = (n : ℂ) • (JCR Dm)) :
    CellJCutLawsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
      hVe hpe hVz Dm n :=
  cellJCutLaws_of_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer hVe hpe hVz c h hv hcab n hgram
    (cellJCutMul_frobeniusOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c h hv hcab)

/-- **`r_(J,C)` keeps the cut range** (`hJP` for `e = J`; Lemma 15.17), read from the carriers of a fine cut, the end
cuts passing the crossings. -/
theorem cellJPair3_keep_cutRangeOf (c : FineCut d.conjMirror) {Dm : (Co) ⟶ (Co)}
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CellEndCutReadsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c Dm Dw Dc)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hcab : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c)
    (hc3 : (c.vacuum.jCutRangeW Dw ▷ c.strands.hostObj) ≫ c.crossings.hostCable3 =
      c.crossings.hostCable3 ≫ (c.strands.hostObj ◁ c.vacuum.jCutRangeW Dw)) :
    (((JCR Dm) ▷ (Co)) ≫ (P3)) ≫ ((Co) ◁ (JCR Dm)) = ((JCR Dm) ▷ (Co)) ≫ (P3) := by
  have aJ := cellJCutRange_readsOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c h hv
  obtain ⟨ΦJ, hJr, hJc⟩ := aJ
  have pj := c.cJCutRangeW_proj h.laws h.opens
  have hJ := c.opens_jCutRangeW h.opens
  have hc : (c.cJCutRangeW Dc ▷ c.cHost) ≫ c.cHostCable3 = c.cHostCable3 ≫ (c.cHost ◁ c.cJCutRangeW Dc) :=
    Opens.eq c.r_pos ((hJ.whiskerRight _).comp c.opens_hostCable3) (c.opens_hostCable3.comp (hJ.whiskerLeft _))
      hc3
  have hT : c.cJCutRangeW Dc ≫ c.cTotalZero = c.cJCutRangeW Dc := by
    unfold FineCut.cJCutRangeW
    rw [Category.assoc, c.cJRange_cTotalZero]
  exact cellJPair3_keep_of M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hcab hJr hJc (Structure.pass_keep_of_comm pj.1 hT hc)


end SymPlGH.Evaluation.Odd.Record
