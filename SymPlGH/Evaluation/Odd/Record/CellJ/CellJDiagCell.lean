module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaCrossed
public import SymPlGH.Evaluation.Odd.Record.FineCutDiagPoint
public import SymPlGH.Evaluation.Odd.Record.FineCutLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The diagonal of the centre of the vacuum at the cell (Lemma 15.17)

Lemma 15.17, Section 15 (equations between lifted maps hold when they
hold at the matching cut).

* `cellJDiag`: **the diagonal of the centre of the vacuum at the cell**, `η m^* (e ⊗ e) (Λ ⊗ 1)` on two host letters;
* `cellJDiag_reads`, `cellJDiag_coord`: it is read at the matching cut, and its reading is the diagonal on the carriers
  of any fine cut of the conjugate-mirror datum.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

/-- A congruence of the shape of the diagonal in coordinates. -/
theorem coord_diag_congr {Q : Coord} {Eta Eta' : 𝟙_ Coord ⟶ Q} {Mu Mu' : Q ⊗ Q ⟶ Q} {E E' L L' : Q ⟶ Q}
    (h1 : Eta = Eta') (h2 : Mu = Mu') (h3 : E = E') (h4 : L = L') :
    (Eta ≫ Coord.dagger.adjoint Mu ≫ (E ⊗ₘ E)) ≫ (L ▷ Q) =
      (Eta' ≫ Coord.dagger.adjoint Mu' ≫ (E' ⊗ₘ E')) ≫ (L' ▷ Q) := by
  subst h1 h2 h3 h4
  rfl

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut


without_info_trees
open scoped Record.RNatCell.Notation.CX

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The diagonal on the carriers, as a map of coordinates.** -/
theorem coord_mat_cJDiag :
    Coord.mat ((coordHostUnit (S := S) (T := T) ≫ Coord.dagger.adjoint (coordHostMul (d := d)) ≫
        (coordVacE (d := d) ⊗ₘ coordVacE (d := d))) ≫
      (Coord.ofMat (X := (CX true) ⊗ (CX false)) (Y := (CX true) ⊗ (CX false)) (PassedCarrier.mat c.cLoop) ▷
        ((CX true) ⊗ (CX false)))) = PassedCarrier.mat c.cJDiag := by
  rw [c.cJDiag_eq_host]
  rfl

/-- **The diagonal is central for the product between the range projections**, on the carriers, without the scale,
written with the compressed cable. -/
theorem cJDiag_central_T : (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫
      ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) =
    (ρ_ (c.cHost ⊗ c.cHost)).inv ≫ ((c.cHost ⊗ c.cHost) ◁ c.cJDiag) ≫
      ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) := by
  have h := c.cJDiag_central
  unfold FineCut.cJMul at h
  simp only [Linear.comp_smul] at h
  have h' := smul_right_injective _ c.jMulScale_ne_zero h
  rw [← c.cJMulR_eq_T]
  exact h'

/-- **The diagonal is idempotent up to the scale for the product between the range projections**, on the carriers,
written with the compressed cable. -/
theorem cJDiag_mul_self_T : c.cJDiag ≫ (λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫
      ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) =
    (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹ • c.cJDiag := by
  have h := c.cJDiag_mul_self
  unfold FineCut.cJMul at h
  simp only [Linear.comp_smul] at h
  rw [← c.cJMulR_eq_T]
  conv_rhs => rw [← h]
  rw [smul_smul, inv_mul_cancel₀ c.jMulScale_ne_zero, one_smul]

/-- **The pair of host units from the diagonal**, on the carriers, without scales: `η ⊗ η = q (1 ⊗ η^* η)`. -/
theorem cUnitPair_diag : c.cUnitPair =
    c.cJDiag ≫ (c.cHost ◁ (PassedCarrier.adj c.cHostUnit ≫ c.cHostUnit)) := by
  have hk : (c.vacuum.k : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one c.vacuum.k_mul
  have hk' : c.vacuum.k' = ((c.vacuum.k : ℂ))⁻¹ := eq_inv_of_mul_eq_one_right c.vacuum.k_mul
  have hc : star c.vacuum.k' = c.vacuum.k' := by
    rw [hk', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hd : (c.vacuum.V.dB : ℂ) ≠ 0 := c.vacuum_dB_ne_zero
  have h := c.cJDiag_unit
  unfold FineCut.cJUnit FineCut.cVUnit at h
  rw [PassedCarrier.adj_smul, hc] at h
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul, smul_smul] at h
  have hne : c.vacuum.k' ^ 2 * ((c.vacuum.V.dB : ℂ))⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one c.vacuum.k_mul)) (inv_ne_zero hd)
  refine smul_right_injective _ hne (h.trans ?_)
  congr 1
  ring

/-- The host unit is fixed by the loop projection, on the carriers. -/
theorem cHostUnit_loop : c.cHostUnit ≫ c.cLoop = c.cHostUnit :=
  Opens.eq c.r_pos (c.opens_hostUnit.comp c.opens_loop) c.opens_hostUnit c.vacuum.hostUnit_loopProjH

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



/-- **The diagonal of the centre of the vacuum at the cell** (Lemma 15.17): the separability tensor of the
vacuum written on the host, `η m^* (e ⊗ e)`, with the projection `Λ` onto the crossed commutant on its first leg. -/
def cellJDiag : 𝟙_ _ ⟶ (Co) ⊗ (Co) :=
  ((etaC) ≫ (EDagC).adjoint (muC) ≫ ((Ev) ⊗ₘ (Ev))) ≫ ((Lam) ▷ (Co))

/-- **The diagonal at the cell is read** at the matching cut from the readings of its parts. -/
theorem cellJDiag_reads
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    Detectors.PaddingPresentations.ReadsL₂ (UPr true) (Detectors.PaddingPresentations.tensor (QC) (QC))
      (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer
        hVe hpe hVz) (QΦ) := by
  have hΛ := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz hv
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hM := cellHostMul_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hη := cellJEta_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have h := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_comp hη
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_adjoint hM)
      (Detectors.PaddingPresentations.readsL₂_tensor hE hE)))
    (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC) hΛ)
  exact h

/-- **The reading of the diagonal at the cell is the diagonal on the carriers** of any fine cut of the
conjugate-mirror datum. -/
theorem cellJDiag_coord (c : Fine.FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat (QΦ) = PassedCarrier.mat c.cJDiag := by
  have e1 := cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e2 := cellHostMulΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have e3 := cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have e4 := cellLambdaΦ_eq_cLoop M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw c rfl rfl rfl rfl
  exact (congrArg SymPlGH.Evaluation.Frames.Coord.mat (Fine.coord_diag_congr (Q := (QC).Xo) e1 e2 e3 e4)).trans
    c.coord_mat_cJDiag

set_option maxHeartbeats 1000000 in
/-- **The diagonal lies in the range `J′` at the cell** (Lemma 15.17), from the law on the carriers of any fine cut of
the conjugate-mirror datum. -/
theorem cellJDiag_range (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz ≫ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
        lxfer hVe hpe hVz =
      cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz := by
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hΛr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz hv
  have hcomp := Detectors.PaddingPresentations.readsL₂_comp hQ (cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1
    pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz hΛr)
  have hΛ := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hj := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hc := congrArg PassedCarrier.mat c.cJDiag_range
  exact readsL₂_eq_of_reading_eq hcomp hQ (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans
    (congrArg₂ HMul.hMul hj hu)).trans (((PassedCarrier.mat_comp _ _).symm.trans hc).trans hu.symm))

set_option maxHeartbeats 4000000 in
/-- **The diagonal is central for the product between the range projections at the cell** (Lemma 15.17), from the
law on the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellJDiag_central_raw (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    (λ_ ((Co) ⊗ (Co))).inv ≫ (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz ▷ ((Co) ⊗ (Co))) ≫ ((RgC) ⊗ₘ (RgC)) ≫ (RawC) ≫ (RgC) =
      (ρ_ ((Co) ⊗ (Co))).inv ≫ (((Co) ⊗ (Co)) ◁ cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
        keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) ≫ ((RgC) ⊗ₘ (RgC)) ≫ (RawC) ≫ (RgC) := by
  have hΛr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz hv
  have hΛ := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Fine.readsL₂_leftUnitor_inv (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hQ) hY)
  have hRt := Detectors.PaddingPresentations.readsL₂_comp (readsL₂_rightUnitor_inv' (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC2) hQ) hY)
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hc0 := c.cJDiag_central_T
  exact readsL₂_eq_of_reading_eq hL hRt
    ((((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
            hu)).trans (PassedCarrier.mat_whiskerRight c.cJDiag (c.cHost ⊗ c.cHost)).symm))).trans
        (PassedCarrier.mat_comp (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
            c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv _).trans (PassedCarrier.mat_leftUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (λ_ (c.cHost ⊗ c.cHost)).inv ((c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ ((c.cJRange ⊗ₘ
          c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm).trans
      ((congrArg PassedCarrier.mat hc0).trans
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft _ _).trans (congrArg (fun a => (1 : Matrix _ _ ℂ) ⊗ₖ a)
            hu)).trans (PassedCarrier.mat_whiskerLeft (c.cHost ⊗ c.cHost) c.cJDiag).symm))).trans
        (PassedCarrier.mat_comp ((c.cHost ⊗ c.cHost) ◁ c.cJDiag) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
            c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_rightUnitor_inv _).trans (PassedCarrier.mat_rightUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (ρ_ (c.cHost ⊗ c.cHost)).inv (((c.cHost ⊗ c.cHost) ◁ c.cJDiag) ≫ ((c.cJRange ⊗ₘ
          c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm).symm))

set_option maxHeartbeats 4000000 in
/-- **The diagonal is idempotent up to the scale for the product between the range projections at the cell**
(Lemma 15.17): `q (q ▷ 1) (2) = (d_B k²)⁻¹ q`, with `d_B`, `k` the scales of the vacuum of any fine cut of the
conjugate-mirror datum. -/
theorem cellJDiag_mul_self_raw (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz ≫ (λ_ ((Co) ⊗ (Co))).inv ≫ (cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ▷ ((Co) ⊗ (Co))) ≫ ((RgC) ⊗ₘ (RgC)) ≫ (RawC) ≫ (RgC) =
      (((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹ • cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hΛr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz hv
  have hΛ := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hL := Detectors.PaddingPresentations.readsL₂_comp hQ
    (Detectors.PaddingPresentations.readsL₂_comp (Fine.readsL₂_leftUnitor_inv (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hQ) hY))
  have hS := Detectors.PaddingPresentations.readsL₂_smul
    ((((c.vacuum.V.dB : ℂ) * (c.vacuum.k : ℂ) ^ 2))⁻¹) hQ
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have hc0 := c.cJDiag_mul_self_T
  exact readsL₂_eq_of_reading_eq hL hS
    ((((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
            hu)).trans (PassedCarrier.mat_whiskerRight c.cJDiag (c.cHost ⊗ c.cHost)).symm))).trans
        (PassedCarrier.mat_comp (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
            c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv _).trans (PassedCarrier.mat_leftUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (λ_ (c.cHost ⊗ c.cHost)).inv ((c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫ ((c.cJRange ⊗ₘ
          c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm) hu)).trans
      (PassedCarrier.mat_comp c.cJDiag ((λ_ (c.cHost ⊗ c.cHost)).inv ≫ (c.cJDiag ▷ (c.cHost ⊗ c.cHost)) ≫
        ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm).trans
      ((congrArg PassedCarrier.mat hc0).trans
        (((PassedCarrier.mat_smul _ _).trans (congrArg (fun a => _ • a) hu.symm)).trans
          (SymPlGH.Evaluation.Frames.Coord.mat_smul _ _).symm)))

set_option maxHeartbeats 2000000 in
/-- **The pair of units of the host from the diagonal at the cell** (Lemma 15.17, unscaled): the counit contraction of
the second letter followed by the unit takes the diagonal to `η ⊗ η`. -/
theorem cellJDiag_unit_raw (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) :
    (λ_ (𝟙_ _)).inv ≫ ((etaC) ⊗ₘ (etaC)) = cellJDiag M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ≫ ((Co) ◁ ((EDagC).adjoint (etaC) ≫ (etaC))) := by
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hu0 := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw c
  have hQ := cellJDiag_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    h_vv lxfer hVe hpe hVz hv
  have hη := cellJEta_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hRt := Detectors.PaddingPresentations.readsL₂_comp hQ (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_adjoint hη) hη))
  have e1 := cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have mη : SymPlGH.Evaluation.Frames.Coord.mat (adjC (EtaΦ) ≫ (EtaΦ)) =
      PassedCarrier.mat (PassedCarrier.adj c.cHostUnit ≫ c.cHostUnit) :=
    (congrArg (fun f => SymPlGH.Evaluation.Frames.Coord.mat (adjC f ≫ f)) e1).trans rfl
  have hu := cellJDiag_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    c
  have e : SymPlGH.Evaluation.Frames.Coord.mat ((QΦ) ≫ ((QC).Xo ◁ (adjC (EtaΦ) ≫ (EtaΦ)))) =
      PassedCarrier.mat c.cUnitPair :=
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      ((SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft _ _).trans ((congrArg (fun a => (1 : Matrix _ _ ℂ) ⊗ₖ a)
        mη).trans (PassedCarrier.mat_whiskerLeft c.cHost _).symm)) hu)).trans
      (PassedCarrier.mat_comp c.cJDiag _).symm).trans (congrArg PassedCarrier.mat c.cUnitPair_diag.symm)
  exact readsL₂_eq_of_reading_eq hU hRt (hu0.trans e.symm)

set_option maxHeartbeats 1000000 in
/-- **The unit of the host is fixed by the projection `Λ` onto the crossed commutant at the cell** (Lemma 15.17: the
unit equalizes), from the carriers of any fine cut of the conjugate-mirror datum. -/
theorem cellJEta_lambda (c : Fine.FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer) : (etaC) ≫ (Lam) = (etaC) := by
  have hΛr := cellJLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz hv
  have hΛ := cellJLambda_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw c
  have hη := cellJEta_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e1 := cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have mη : SymPlGH.Evaluation.Frames.Coord.mat (EtaΦ) = PassedCarrier.mat c.cHostUnit :=
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat e1).trans rfl
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hη hΛr) hη
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hΛ mη)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat c.cHostUnit_loop)).trans mη.symm))

set_option maxHeartbeats 1000000 in
/-- **The unit of the host lies in the vacuum at the cell** (Lemma 15.17), from the carriers of any fine cut of the
conjugate-mirror datum. -/
theorem cellJEta_vac (c : Fine.FineCut d.conjMirror) : (etaC) ≫ (Ev) = (etaC) := by
  have hE := cellJVacE_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have hη := cellJEta_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e1 := cellJEtaΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have e3 := cellJVacEΦ_eq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
  have mη : SymPlGH.Evaluation.Frames.Coord.mat (EtaΦ) = PassedCarrier.mat c.cHostUnit :=
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat e1).trans rfl
  have mE : SymPlGH.Evaluation.Frames.Coord.mat (EΦ) = PassedCarrier.mat c.cVacE :=
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat e3).trans rfl
  exact readsL₂_eq_of_reading_eq (Detectors.PaddingPresentations.readsL₂_comp hη hE) hη
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul mE mη)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat c.cHostUnit_vac)).trans mη.symm))

end SymPlGH.Evaluation.Odd.Record
