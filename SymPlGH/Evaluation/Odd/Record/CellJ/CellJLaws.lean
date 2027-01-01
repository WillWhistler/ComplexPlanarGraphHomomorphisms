module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitJoin
public import SymPlGH.Evaluation.Odd.Record.FineCutLaws
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The laws of the comparison code at the cell (Lemma 15.17)

See Lemma 15.17.

The laws are read from those on the carriers of any fine cut of the conjugate-mirror datum (`FineCutLaws`): both
sides are read at the cell, the readings have equal coordinates by the joins, and a reading determines its map. They
take a reading `ΦΛ` of `Λ` that is the coordinate image of the loop projection, and a reading `T` of the passage of
`X_t ⊗ X_f` through the host whose compression is the compressed host cable.

* `cJPairMul_coord`, `cJMulR_coord`: the readings of the product on two elements of the range, and of the product
  before its scale, are the coordinate images of the compressed products on the range of the fine carriers;
* `readsL₂_rightUnitor_inv'`: the inverse right unitor is read as that of the coordinates;
* `cellJScale_mul`: the scales of the product and of the unit of the comparison code at the cell multiply to `1`;
* `cJUncutRange_pairMul_cell`: **the product of two elements of the range lies in the range** at the cell;
* `cJUnit_mul_cell`, `mul_cJUnit_cell`: **the unit of the comparison code is a two-sided unit of its product**;
* `cJMul_assoc_cell`: **the product of the comparison code is associative**.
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
open scoped Notation.PJ

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.Incl_cellJ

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


/-- **The reading of the product (2) on two elements of the range is the coordinate image of the compressed product
(2) on the range of the fine carriers.** -/
theorem cJPairMul_coord (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    SymPlGH.Evaluation.Frames.Coord.mat (((ΦRg ΦΛ) ⊗ₘ (ΦRg ΦΛ)) ≫ (ΦMR T)) =
      PassedCarrier.mat ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT) := by
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
    (d.conjMirror_totalZeroPair false) c hΛ
  have hmr := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft c hTc
  exact ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hmr
    (((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hjW hjW)).trans
      (PassedCarrier.mat_tensorHom _ _).symm))).trans (PassedCarrier.mat_comp _ _).symm

set_option maxHeartbeats 2000000 in
/-- **The product of two elements of the range lies in the range** at the cell (Lemma 15.17), from the law on the
carriers of any fine cut of the conjugate-mirror datum. -/
theorem cJUncutRange_pairMul_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    (cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe
        hpe hVz ⊗ₘ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        h_vv lxfer hVe hpe hVz) ≫ cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
        hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ≫ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz = (cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ⊗ₘ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL
        pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) ≫ cJMulRaw M xfer O hV hp pDL
        pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hX0 := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR) hM
  have hL := Detectors.PaddingPresentations.readsL₂_comp hX0 hR
  have hX := cJPairMul_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      c hΛ hTc
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
    (d.conjMirror_totalZeroPair false) c hΛ
  have hlaw : ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT) ≫ c.cJRange =
      (c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT := by
    rw [c.cJRange_pairMulRawT, Category.assoc, c.cJUncutRange_pairMul]
  have e := readsL₂_eq_of_reading_eq hL hX0
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hX)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg _ hlaw)).trans hX.symm))
  rw [← Category.assoc]
  exact e

/-- The two scales of the comparison code at the cell multiply to `1`. -/
theorem cellJScale_mul :
    (((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer :
        ℝ) : ℂ) * cellJk M d ^ 2) * ((cellJk M d)⁻¹ ^ 2 * ((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer : ℝ) : ℂ)⁻¹) = 1 := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have hk : cellJk M d ^ 2 ≠ 0 := by
    rw [cellJk_sq M d c]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr c.strands.KR.s_pos.ne') (Nat.cast_ne_zero.mpr c.strands.KL.s_pos.ne')
  have hd : ((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Structure.RangeCentre.dB_pos _).ne'
  generalize cellJk M d = k at hk ⊢
  generalize ((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer : ℝ) : ℂ) = δ at hd ⊢
  have hk' : k ≠ 0 := fun h => hk (by rw [h, zero_pow two_ne_zero])
  rw [inv_pow]
  field_simp

/-- **The reading of the product of the comparison code before its scale is the coordinate image of the product
between the range projections of the fine carriers.** -/
theorem cJMulR_coord (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ false).Xo)}
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    SymPlGH.Evaluation.Frames.Coord.mat (((ΦRg ΦΛ) ⊗ₘ (ΦRg ΦΛ)) ≫ (ΦMR T) ≫ (ΦRg ΦΛ)) =
      PassedCarrier.mat ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) := by
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
    (d.conjMirror_totalZeroPair false) c hΛ
  have hmr := cJMulRaw_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft c hTc
  exact ((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hmr)).trans (PassedCarrier.mat_comp
        _ _).symm)
    (((SymPlGH.Evaluation.Frames.Coord.mat_tensorHom _ _).trans (congrArg₂ (fun a b => a ⊗ₖ b) hjW hjW)).trans
      (PassedCarrier.mat_tensorHom _ _).symm))).trans (PassedCarrier.mat_comp _ _).symm

set_option maxHeartbeats 4000000 in
/-- **The unit of the comparison code is a left unit of its product at the cell** (Lemma 15.17), from the law on the
carriers of any fine cut of the conjugate-mirror datum. -/
theorem cJUnit_mul_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    (λ_ ((Co) ⊗ (Co))).inv ≫ (cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer ▷ ((Co) ⊗ (Co))) ≫ cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz = cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hTot := Detectors.PaddingPresentations.readsL₂_comp (Fine.readsL₂_leftUnitor_inv (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hU) hY)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
    (d.conjMirror_totalZeroPair false) c hΛ
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hu := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw c
  have hc0 := c.cUnitPair_mulRaw
  rw [c.cJMulR_eq_T] at hc0
  have hraw := readsL₂_eq_of_reading_eq hTot hR
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
            hu)).trans
          (PassedCarrier.mat_whiskerRight c.cUnitPair (c.cHost ⊗ c.cHost)).symm))).trans
        (PassedCarrier.mat_comp (c.cUnitPair ▷ (c.cHost ⊗ c.cHost)) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
            c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_leftUnitor_inv _).trans (PassedCarrier.mat_leftUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (((PassedCarrier.mat_comp (λ_ (c.cHost ⊗ c.cHost)).inv ((c.cUnitPair ▷ (c.cHost ⊗ c.cHost)) ≫ ((c.cJRange ⊗ₘ
          c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm.trans
        (congrArg PassedCarrier.mat hc0)).trans hjW.symm))
  delta cJUnit cJMul
  rw [whiskerRight_smul_comp, Linear.comp_smul]
  conv_lhs => arg 1; rw [cellJScale_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer]
  rw [one_smul]
  exact hraw

/-- The inverse right unitor is read as the inverse right unitor of the coordinates. -/
theorem readsL₂_rightUnitor_inv' {C' : Type*} [Category C'] [MonoidalCategory C'] [Preadditive C']
    [Linear ℂ C'] [MonoidalPreadditive C'] [MonoidalLinear ℂ C'] {d' : MonoidalDagger C'}
    {κ : Detectors.PadCoordReading d'} {Mp Hp X : C'} (P : Detectors.PaddingPresentations κ Mp Hp X)
    (lc : ∀ {A B : C'} {f g : A ⟶ B}, Mp ◁ f = Mp ◁ g → f = g)
    (rc : ∀ {A B : C'} {f g : A ⟶ B}, f ▷ Hp = g ▷ Hp → f = g) :
    Detectors.PaddingPresentations.ReadsL₂ P (Detectors.PaddingPresentations.tensor P
        (Detectors.PaddingPresentations.unit (κ := κ) lc rc)) (ρ_ X).inv (ρ_ P.Xo).inv := by
  have h := Detectors.PaddingPresentations.readsL₂_adjoint (Detectors.PaddingPresentations.readsL₂_rightUnitor P lc rc)
  rw [d'.adjoint_rightUnitor] at h
  exact Detectors.PaddingPresentations.readsL₂_coord_congr h
      (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_rightUnitor _)

set_option maxHeartbeats 4000000 in
/-- **The unit of the comparison code is a right unit of its product at the cell** (Lemma 15.17), from the law on the
carriers of any fine cut of the conjugate-mirror datum. -/
theorem mul_cJUnit_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    (ρ_ ((Co) ⊗ (Co))).inv ≫ (((Co) ⊗ (Co)) ◁ cJUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer) ≫ cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz = cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hU := cellUnitPair_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
  have hTot := Detectors.PaddingPresentations.readsL₂_comp (readsL₂_rightUnitor_inv' (QC2) (PJ true).left_cancel (PJ
      true).right_cancel)
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC2) hU) hY)
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true)
    (d.conjMirror_totalZeroPair false) c hΛ
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hu := cellUnitPair_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw c
  have hc0 := c.mulRaw_cUnitPair
  rw [c.cJMulR_eq_T] at hc0
  have hraw := readsL₂_eq_of_reading_eq hTot hR
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
        (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft _ _).trans (congrArg (fun a => (1 : Matrix _ _ ℂ) ⊗ₖ a)
            hu)).trans
          (PassedCarrier.mat_whiskerLeft (c.cHost ⊗ c.cHost) c.cUnitPair).symm))).trans
        (PassedCarrier.mat_comp ((c.cHost ⊗ c.cHost) ◁ c.cUnitPair) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
            c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_rightUnitor_inv _).trans (PassedCarrier.mat_rightUnitor_inv (c.cHost ⊗
          c.cHost)).symm))).trans
      (((PassedCarrier.mat_comp (ρ_ (c.cHost ⊗ c.cHost)).inv (((c.cHost ⊗ c.cHost) ◁ c.cUnitPair) ≫ ((c.cJRange ⊗ₘ
          c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))).symm.trans
        (congrArg PassedCarrier.mat hc0)).trans hjW.symm))
  delta cJUnit cJMul
  rw [whiskerLeft_smul_comp, Linear.comp_smul]
  conv_lhs => arg 1; rw [cellJScale_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer]
  rw [one_smul]
  exact hraw

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **The product of the comparison code at the cell is associative** (Lemma 15.17), from the law on the carriers of
any fine cut of the conjugate-mirror datum. -/
theorem cJMul_assoc_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ) (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ =
        PassedCarrier.mat c.cLoop)
    {T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo}
    (hT : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
        (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
        positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T)
    (hTc : SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))) :
    (cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe
        hVz ▷ ((Co) ⊗ (Co))) ≫ cJMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw h_vv lxfer hVe hpe hVz =
      (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).hom ≫ (((Co) ⊗ (Co)) ◁ cJMul M xfer O hV hp pDL pAR pL1 pLv pAL
          pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) ≫ cJMul M xfer O hV hp pDL pAR
          pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hM := cJMulRaw_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hT
  have hY := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_tensor hR hR)
      (Detectors.PaddingPresentations.readsL₂_comp hM hR)
  have hL := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerRight (QC2) hY)
      hY
  have hRr := Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_assoc (QC2) (QC2)
      (QC2))
    (Detectors.PaddingPresentations.readsL₂_comp (Detectors.PaddingPresentations.readsL₂_whiskerLeft (QC2) hY) hY)
  have hYc := cJMulR_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c
      hΛ hTc
  have hc0 := c.cPairMulRaw_assoc
  rw [c.cJMulR_eq_T] at hc0
  have hraw := readsL₂_eq_of_reading_eq hL hRr
    (((((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
      (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerRight _ _).trans (congrArg (fun a => a ⊗ₖ (1 : Matrix _ _ ℂ))
          hYc)).trans
      (PassedCarrier.mat_whiskerRight ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) (c.cHost ⊗
          c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange) ▷ (c.cHost ⊗ c.cHost))
          ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange)).symm).trans (congrArg PassedCarrier.mat hc0)).trans
          (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul
      (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hYc
      (((SymPlGH.Evaluation.Frames.Coord.mat_whiskerLeft _ _).trans (congrArg (fun a => (1 : Matrix _ _ ℂ) ⊗ₖ a)
          hYc)).trans
      (PassedCarrier.mat_whiskerLeft (c.cHost ⊗ c.cHost) ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫
          c.cJRange)).symm))).trans
      (PassedCarrier.mat_comp ((c.cHost ⊗ c.cHost) ◁ ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange))
          ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange)).symm)
      ((SymPlGH.Evaluation.Frames.Coord.mat_associator_hom _ _ _).trans (PassedCarrier.mat_associator_hom (c.cHost ⊗
          c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).symm))).trans
      (PassedCarrier.mat_comp (α_ (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost) (c.cHost ⊗ c.cHost)).hom (((c.cHost ⊗
          c.cHost) ◁ ((c.cJRange ⊗ₘ c.cJRange) ≫ c.cPairMulRawT ≫ c.cJRange)) ≫ ((c.cJRange ⊗ₘ c.cJRange) ≫
          c.cPairMulRawT ≫ c.cJRange))).symm).symm)
  have e1 := assoc_smul ((cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw h_vv lxfer hVe hpe hVz ⊗ₘ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
      l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) ≫ cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
      keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz ≫ cJRange M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz) (((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer : ℝ) : ℂ) * cellJk M d ^ 2)
  exact e1.1.trans ((congrArg (fun f => ((((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer : ℝ) : ℂ) * cellJk M d ^ 2) * (((cellJdB M xfer O hV hp pDL pAR pL1 pLv pAL
      pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer : ℝ) : ℂ) * cellJk M d ^ 2)) • f) hraw).trans
      e1.2.symm)

end SymPlGH.Evaluation.Odd.Record
