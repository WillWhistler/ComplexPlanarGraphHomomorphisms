module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPointLaws
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The diagonal of the centre lies in the cut range of the comparison code (Lemma 15.17)

See Lemma 15.17.

* `Structure.point_conjCut`, `Structure.conjCut_comp_range`: for a range `J′ = j^* R j` conjugated by an isometry `j`
  and an end cut `E` fixing the vacuum, a point of `J′` in the vacuum on both letters lies in the cut range
  `j^* j (E ⊗ E) J′ j^* j`, and the cut range lies in `J′`;
* `cellJDiag_vac`: at the cell the diagonal lies in the vacuum on both host letters;
* `cellJDiag_cutRange`: hence it lies in the cut range, for an end cut fixing the vacuum;
  `cJCutRange_range`, `cJRange_cutRange`: the cut range lies in `J′`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A point of the conjugated range in the vacuum lies in the cut range.** -/
theorem point_conjCut {X H : C} (P : 𝟙_ C ⟶ H ⊗ H) (I : X ⟶ H ⊗ H) (aI : H ⊗ H ⟶ X) (hI : I ≫ aI = 𝟙 X)
    (R : X ⟶ X) (E D : H ⟶ H) (hvac : P ≫ (E ⊗ₘ E) = P) (hcut : E ≫ D = E) (hR : P ≫ (aI ≫ R ≫ I) = P) :
    P ≫ (aI ≫ (I ≫ ((D ⊗ₘ D) ≫ (aI ≫ R ≫ I)) ≫ aI) ≫ I) = P := by
  have h1 : P ≫ aI ≫ I = P := by
    calc P ≫ aI ≫ I = (P ≫ aI ≫ R ≫ I) ≫ aI ≫ I := by rw [hR]
      _ = P := by simp only [Category.assoc, reassoc_of% hI]; exact hR
  have h2 : P ≫ (D ⊗ₘ D) = P := by
    calc P ≫ (D ⊗ₘ D) = (P ≫ (E ⊗ₘ E)) ≫ (D ⊗ₘ D) := by rw [hvac]
      _ = P := by rw [Category.assoc, tensorHom_comp_tensorHom, hcut, hvac]
  simp only [Category.assoc, reassoc_of% h1, reassoc_of% h2, reassoc_of% hI]
  exact hR

/-- **The cut range lies in the conjugated range.** -/
theorem conjCut_comp_range {X H : C} (I : X ⟶ H) (aI : H ⟶ X) (hI : I ≫ aI = 𝟙 X) (D₂ : H ⟶ H) (R : X ⟶ X)
    (hRR : (aI ≫ R ≫ I) ≫ (aI ≫ R ≫ I) = aI ≫ R ≫ I) :
    (aI ≫ (I ≫ (D₂ ≫ (aI ≫ R ≫ I)) ≫ aI) ≫ I) ≫ (aI ≫ R ≫ I) = aI ≫ (I ≫ (D₂ ≫ (aI ≫ R ≫ I)) ≫ aI) ≫ I := by
  simp only [Category.assoc, reassoc_of% hI] at hRR ⊢
  rw [hRR]

section Dagger

variable {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C'] [Linear ℂ C']
  [MonoidalPreadditive C'] [MonoidalLinear ℂ C']

/-- **A self-adjoint projection below a self-adjoint `R` on the right is below it on the left.** -/
theorem comp_eq_of_adjoint (Dg : MonoidalDagger C') {X : C'} (P R : X ⟶ X) (h : P ≫ R = P)
    (hP : Dg.adjoint P = P) (hR : Dg.adjoint R = R) : R ≫ P = P := by
  have e := congrArg Dg.adjoint h
  rwa [Dg.adjoint_comp, hP, hR] at e

end Dagger

end SymPlGH.Evaluation.Odd.Structure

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


open scoped Notation.Shc Notation.actc Notation.ExtC Notation.EDagC Notation.UReal_cellJ Notation.Real_cellJ Notation.Retr
  Notation.URet Notation.Hut_cellJ Notation.PLift Notation.PFam Notation.Co Notation.CrossE Notation.muC Notation.etaC
  Notation.Incl_cellJ Notation.Law Notation.Symm Notation.Pre Notation.LetM Notation.PJ Notation.LetH RNatCell.Notation.VL
  Notation.XoC Notation.PX Notation.adjC RNatCell.Notation.UVF RNatCell.Notation.UVT Notation.VPf Notation.VPt
  Notation.VFam Notation.QC Notation.UPr Notation.Ev RNatCell.Notation.Vp RNatCell.Notation.Lam RNatCell.Notation.kk
  Notation.EtaΦ Notation.MulΦ Notation.uT Notation.uF Notation.τc Notation.RR Notation.ΦL Notation.VpΦ Notation.EΦ
  Notation.UF Notation.UT Notation.Φτ Notation.Φi Notation.QCn Notation.QC2 Notation.LamC Notation.ΦRg Notation.LPt
  Notation.LPf Notation.LPn Notation.RgC Notation.RawC


set_option maxHeartbeats 1000000 in
/-- **The diagonal of the centre at the cell lies in the vacuum on both host letters** (Lemma 15.17), from the law on
the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellJDiag_vac (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz ≫ ((Ev) ⊗ₘ (Ev)) =
      cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz := by
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have e3 := cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have mE : SymPlGH.Evaluation.Frames.Coord.mat (EΦ) = PassedCarrier.mat c.cVacE :=
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat e3).trans rfl
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hc : c.cJDiag ≫ (c.cVacE ⊗ₘ c.cVacE) = c.cJDiag :=
    Opens.eq c.r_pos (c.opens_jDiag.comp (c.opens_vacE.tensor c.opens_vacE)) c.opens_jDiag c.vacuum.jDiag_vac
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hQ
      (Detectors.PaddingPresentations.readsL₂_tensor hE hE)) hQ
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      ((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (· ⊗ₖ ·) mE mE)) hu)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat hc)).trans hu.symm))

set_option maxHeartbeats 1000000 in
/-- **The diagonal of the centre at the cell lies in the cut range** (Lemma 15.17), for an end cut fixing the
vacuum. -/
theorem cellJDiag_cutRange (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) (Dm : (Co) ⟶ (Co))
    (hvac : (Ev) ≫ Dm = (Ev)) :
    cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz ≫ cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw h_vv lxfer hVe hpe hVz Dm =
      cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz := by
  have hcut := hvac
  have hdv := cellJDiag_vac M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hv
  have hR := cellJDiag_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hv
  have a := Structure.point_conjCut _ (Incl) ((EDagC).adjoint (Incl))
    (cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz) _ _ _ hdv hcut hR
  exact a

set_option maxHeartbeats 1000000 in
/-- **The cut range lies in the range `J′`.** -/
theorem cJCutRange_range (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) (Dm : (Co) ⟶ (Co)) :
    cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm ≫ (RgC) =
      cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm := by
  have hRR := cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz c
    (cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz hv)
    (cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c)
  have a := Structure.conjCut_comp_range (Incl) ((EDagC).adjoint (Incl))
    (cellJIncl_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz) (Dm ⊗ₘ Dm)
    (cJRangeY M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
      hpe hVz) hRR
  exact a

set_option maxHeartbeats 1000000 in
/-- **`J′` followed by a self-adjoint cut range is the cut range.** -/
theorem cJRange_cutRange (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) (Dm : (Co) ⟶ (Co))
    (hadj : (EDagC).adjoint (cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm) = cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive
      conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz Dm) :
    (RgC) ≫ cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz Dm =
      cJCutRangeOf M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz Dm := by
  have hRa := cJRange_adjoint_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz c
    (cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz hv)
    (cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c)
  have h1 := cJCutRange_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz c hv Dm
  have a := Structure.comp_eq_of_adjoint (EDagC) _ _ h1 hadj hRa
  exact a

end SymPlGH.Evaluation.Odd.Record
