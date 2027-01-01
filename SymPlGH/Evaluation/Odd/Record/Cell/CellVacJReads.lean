module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCarrier
public import SymPlGH.Evaluation.Odd.Fine.PresentedTwist
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The vacuum lifts of the probes of the cell read at the matching cut (Section 15)

Lemma 15.16 (the lifts and their padded presentations: the lift `X` of `P_B B` and its padding), Section 15 (the
passage of a lift through a probe and its corner value), Lemma 15.16
(the vacuum `e` of the host).

At the cell of the last pair of slots, for the one-letter vacuum lifts `cellVacLift b`:

* `cellVac_joint_reads_false`, `cellVac_joint_reads_true`: the padded presentations of the first powers of the probes at
  the matching cut read the projections of the vacuum lifts as the vacuum projections `cellVacXL`, `cellVacXR`;
* `cellVacUFalse`, `cellVacUTrue` (with `_iso`, `_proj`): coordinate isometries onto their ranges;
  `cellVacPres_false`, `cellVacPres_true`: **the padded presentations of the vacuum lifts at the matching cut**,
  the restrictions of those of the first powers (`PaddingPresentations.lift`);
* `cellVacIncC_reads_false`, `cellVacIncC_reads_true`: the letter of each vacuum lift in its probe is read as its
  coordinate isometry, through the right unitor; `cellVacE_reads_false`, `cellVacE_reads_true`: the vacuum of each
  probe is read as the vacuum projection;
* `cellVacLetter_reads`: **the passage of a vacuum lift through a probe is read** by the presentations of the lift and
  of the probe as any reading of its corner value, compressed by the coordinate isometry of the lift.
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
set_option quotPrecheck false in
set_option hygiene false in
local notation "PJ1" b:max => Detectors.PaddingPresentations.power ((ExtC).side b) (PJ b) 1

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "KwC" => BimCat.wordCoordReading (ReadWords.extRead (actc) (Shc).read)

without_info_trees
open scoped Notation.adjC

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VXL" => cellVacXL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VXR" => cellVacXR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
  hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RgL" => cellVacXL_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "RgR" => cellVacXR_range M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
open scoped RNatCell.Notation.UVF

without_info_trees
open scoped RNatCell.Notation.UVT

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HLf" => cellVacHL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HRf" => cellVacHR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HLt" => cellVacHL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "HRt" => cellVacHR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
  r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "UVFi" => cellVacU_false_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "UVTi" => cellVacU_true_iso M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
  hl₀ r₀ hr₀ hw

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.IncC

without_info_trees
open scoped RNatCell.Notation.VacE

without_info_trees
open scoped Notation.VFix

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped RNatCell.Notation.DW

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "PCo" b:max => presCornerJ M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀
  r₀ hr₀ hw A a b

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "VCut" x:max c:max => cellLiftCorner M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
  roots l₀ hl₀ r₀ hr₀ hw (side := id) (VL) (VFix) (Law) A a x c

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

/-! ### The projections of the vacuum lifts in the padded coordinates of the matching cut -/

/-- **The vacuum of the left probe in the padded coordinates of its first power at the matching cut.** -/
abbrev cellVacXL : XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  cellVacΦL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- **The vacuum of the mirror probe in the padded coordinates of its first power at the matching cut.** -/
abbrev cellVacXR : XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord ⟶ XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord :=
  cellVacΦR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The first power of the left pad crossing is the identity. -/
theorem cellPadX_one_false :
    Detectors.PaddingPresentations.powerCoord ((ExtC).side false) (PX false) 1 =
      𝟙 (XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  MonoidalCategory.id_tensorHom_id (XoC false) (𝟙_ _)

/-- The first power of the right pad crossing is the identity. -/
theorem cellPadX_one_true :
    Detectors.PaddingPresentations.powerCoord ((ExtC).side true) (PX true) 1 =
      𝟙 (XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) :=
  MonoidalCategory.id_tensorHom_id (XoC true) (𝟙_ _)

private theorem sandwich_id₁ {X : SymPlGH.Evaluation.Frames.Coord} {Φ x : X ⟶ X} (hx : x = 𝟙 X) :
    x ≫ Φ ≫ SymPlGH.Evaluation.Frames.Coord.dagger.adjoint x = Φ := by
  subst hx
  rw [SymPlGH.Evaluation.Frames.Coord.dagger.adjoint_id, Category.id_comp, Category.comp_id]

private theorem readsL_coord_eq₁ {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
    [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {κ : Detectors.PadCoordReading dw}
    {Mp Hp X : Cw} {Pr : Detectors.PaddingPresentations κ Mp Hp X} {φ : X ⟶ X} {Φ Φ' : Pr.Xo ⟶ Pr.Xo}
    (h : Pr.ReadsL φ Φ) (e : Φ = Φ') : Pr.ReadsL φ Φ' := e ▸ h

private theorem readsR_coord_eq₁ {Cw : Type*} [Category Cw] [MonoidalCategory Cw] [Preadditive Cw] [Linear ℂ Cw]
    [MonoidalPreadditive Cw] [MonoidalLinear ℂ Cw] {dw : MonoidalDagger Cw} {κ : Detectors.PadCoordReading dw}
    {Mp Hp X : Cw} {Pr : Detectors.PaddingPresentations κ Mp Hp X} {φ : X ⟶ X} {Φ Φ' : Pr.Xo ⟶ Pr.Xo}
    (h : Pr.ReadsR φ Φ) (e : Φ = Φ') : Pr.ReadsR φ Φ' := e ▸ h

/-- **The vacuum lift of the left probe read by the padding of the matching cut** as the vacuum projection (both
presentations). -/
theorem cellVac_joint_reads_false :
    (PJ1 false).ReadsL ((VL) false).proj (VXL) ∧ (PJ1 false).ReadsR ((VL) false).proj (VXL) :=
  ⟨readsL_coord_eq₁ (cellPadJ_power_readsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw false 1 (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).1)
      (sandwich_id₁ (X := XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Φ := VXL)
        (cellPadX_one_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)),
    readsR_coord_eq₁ (cellPadJ_power_readsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw false 1 (cellVacLift_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).2)
      (sandwich_id₁ (X := XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Φ := VXL)
        (cellPadX_one_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))⟩

/-- **The vacuum lift of the mirror probe read by the padding of the matching cut** as the vacuum projection (both
presentations). -/
theorem cellVac_joint_reads_true :
    (PJ1 true).ReadsL ((VL) true).proj (VXR) ∧ (PJ1 true).ReadsR ((VL) true).proj (VXR) :=
  ⟨readsL_coord_eq₁ (cellPadJ_power_readsL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw true 1 (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).1)
      (sandwich_id₁ (X := XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Φ := VXR)
        (cellPadX_one_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw)),
    readsR_coord_eq₁ (cellPadJ_power_readsR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀
      hl₀ r₀ hr₀ hw true 1 (cellVacLift_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
        roots d l₀ hl₀ r₀ hr₀ hw).2)
      (sandwich_id₁ (X := XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord) (Φ := VXR)
        (cellPadX_one_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw))⟩


/-! ### The padded presentations of the vacuum lifts -/

/-- The left vacuum crossing is the range projection `v vᴴ` of an isometry `v`. -/
theorem cellVacXL_range :
    ∃ (r : ℕ) (v : Matrix (XoC false ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord).ι (Fin r) ℂ),
      vᴴ * v = 1 ∧ v * vᴴ = SymPlGH.Evaluation.Frames.Coord.mat (VXL) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (Detectors.unitorConj_adjoint (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.vacuumProj_hermitian false).eq)))
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (Detectors.unitorConj_idem (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.vacuumProj_idem false).eq)))

/-- The right vacuum crossing is the range projection `v vᴴ` of an isometry `v`. -/
theorem cellVacXR_range :
    ∃ (r : ℕ) (v : Matrix (XoC true ⊗ 𝟙_ SymPlGH.Evaluation.Frames.Coord).ι (Fin r) ℂ),
      vᴴ * v = 1 ∧ v * vᴴ = SymPlGH.Evaluation.Frames.Coord.mat (VXR) :=
  SymPlGH.Decision.Spaces.Pair.exists_isometry_of_projection _
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (Detectors.unitorConj_adjoint (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.vacuumProj_hermitian true).eq)))
    (congrArg SymPlGH.Evaluation.Frames.Coord.mat
      (Detectors.unitorConj_idem (SymPlGH.Evaluation.Frames.Coord.hom_ext (d.vacuumProj_idem true).eq)))

/-- **The coordinate isometry onto the vacuum of the left probe** at the matching cut. -/
def cellVacUFalse : (⟨Fin (RgL).choose⟩ : SymPlGH.Evaluation.Frames.Coord) ⟶ (PJ1 false).Xo :=
  SymPlGH.Evaluation.Frames.Coord.ofMat (RgL).choose_spec.choose

/-- **The coordinate isometry onto the vacuum of the mirror probe** at the matching cut. -/
def cellVacUTrue : (⟨Fin (RgR).choose⟩ : SymPlGH.Evaluation.Frames.Coord) ⟶ (PJ1 true).Xo :=
  SymPlGH.Evaluation.Frames.Coord.ofMat (RgR).choose_spec.choose

/-- The left vacuum isometry is an isometry. -/
theorem cellVacU_false_iso : (UVF) ≫ adjC (UVF) = 𝟙 _ :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (RgL).choose_spec.choose_spec.1

/-- The right vacuum isometry is an isometry. -/
theorem cellVacU_true_iso : (UVT) ≫ adjC (UVT) = 𝟙 _ :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (RgR).choose_spec.choose_spec.1

/-- The range projection of the left vacuum isometry is the left vacuum crossing. -/
theorem cellVacU_false_proj : adjC (UVF) ≫ (UVF) = VXL :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (RgL).choose_spec.choose_spec.2

/-- The range projection of the right vacuum isometry is the right vacuum crossing. -/
theorem cellVacU_true_proj : adjC (UVT) ≫ (UVT) = VXR :=
  SymPlGH.Evaluation.Frames.Coord.hom_ext (RgR).choose_spec.choose_spec.2

/-- The left presentation of the first power of the left probe reads the vacuum lift as the range projection of its
coordinate isometry. -/
theorem cellVacJL_false : (PJ1 false).ReadsL ((VL) false).proj (adjC (UVF) ≫ (UVF)) := by
  have h := (cellVac_joint_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).1
  rw [← cellVacU_false_proj] at h
  exact h

/-- The right presentation of the first power of the left probe reads the vacuum lift as the range projection of its
coordinate isometry. -/
theorem cellVacJR_false : (PJ1 false).ReadsR ((VL) false).proj (adjC (UVF) ≫ (UVF)) := by
  have h := (cellVac_joint_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).2
  rw [← cellVacU_false_proj] at h
  exact h

/-- The left presentation of the first power of the mirror probe reads the vacuum lift as the range projection of its
coordinate isometry. -/
theorem cellVacJL_true : (PJ1 true).ReadsL ((VL) true).proj (adjC (UVT) ≫ (UVT)) := by
  have h := (cellVac_joint_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).1
  rw [← cellVacU_true_proj] at h
  exact h

/-- The right presentation of the first power of the mirror probe reads the vacuum lift as the range projection of its
coordinate isometry. -/
theorem cellVacJR_true : (PJ1 true).ReadsR ((VL) true).proj (adjC (UVT) ≫ (UVT)) := by
  have h := (cellVac_joint_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw).2
  rw [← cellVacU_true_proj] at h
  exact h

/-- The left half of the left vacuum lift, read at the matching cut. -/
theorem cellVacHL_false : ∀ A, (KwC).map
    ((.letter (Sum.inr (LetM)) ◁ (((VL) false).proj ▷ A)) ▷ .letter (Sum.inr (LetH))) =
    ((PJ1 false).presL A).hom ≫ ((adjC (UVF) ≫ (UVF)) ▷ _) ≫ ((PJ1 false).presL A).inv :=
  cellVacJL_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The right half of the left vacuum lift, read at the matching cut. -/
theorem cellVacHR_false : ∀ A, (KwC).map
    ((.letter (Sum.inr (LetM)) ◁ (A ◁ ((VL) false).proj)) ▷ .letter (Sum.inr (LetH))) =
    ((PJ1 false).presR A).hom ≫ (_ ◁ (adjC (UVF) ≫ (UVF))) ≫ ((PJ1 false).presR A).inv :=
  cellVacJR_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The left half of the right vacuum lift, read at the matching cut. -/
theorem cellVacHL_true : ∀ A, (KwC).map
    ((.letter (Sum.inr (LetM)) ◁ (((VL) true).proj ▷ A)) ▷ .letter (Sum.inr (LetH))) =
    ((PJ1 true).presL A).hom ≫ ((adjC (UVT) ≫ (UVT)) ▷ _) ≫ ((PJ1 true).presL A).inv :=
  cellVacJL_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- The right half of the right vacuum lift, read at the matching cut. -/
theorem cellVacHR_true : ∀ A, (KwC).map
    ((.letter (Sum.inr (LetM)) ◁ (A ◁ ((VL) true).proj)) ▷ .letter (Sum.inr (LetH))) =
    ((PJ1 true).presR A).hom ≫ (_ ◁ (adjC (UVT) ≫ (UVT))) ≫ ((PJ1 true).presR A).inv :=
  cellVacJR_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw

/-- **The padded presentations of the vacuum lift of the left probe at the matching cut**: the restrictions of those
of the first power of the probe along the coordinate isometry onto the vacuum (Lemma 15.16). -/
abbrev cellVacPres_false :=
  Detectors.PaddingPresentations.lift (PJ false) ((VL) false) (UVF) (UVFi) (HLf) (HRf)

/-- **The padded presentations of the vacuum lift of the mirror probe at the matching cut**: the restrictions of those
of the first power of the probe along the coordinate isometry onto the vacuum (Lemma 15.16). -/
abbrev cellVacPres_true :=
  Detectors.PaddingPresentations.lift (PJ true) ((VL) true) (UVT) (UVTi) (HLt) (HRt)

/-! ### The letters of the vacuum lifts in the probes and the vacua -/

/-- **The letter of the vacuum lift of the left probe in the probe is read as the coordinate isometry of the lift**,
through the right unitor. -/
theorem cellVacIncC_reads_false :
    Detectors.PaddingPresentations.ReadsL₂ (VPf) (PJ false) ((IncC) false) ((UVF) ≫ (ρ_ (PJ false).Xo).hom) :=
  readsL₂_comp_rightUnitor_one (PJ false) (Fine.readsL₂_restrict_incl _ ((VL) false).incl ((VL) false).incl_iso (UVF)
    (UVFi) (HLf) (HRf))

/-- **The letter of the vacuum lift of the mirror probe in the probe is read as the coordinate isometry of the
lift**, through the right unitor. -/
theorem cellVacIncC_reads_true :
    Detectors.PaddingPresentations.ReadsL₂ (VPt) (PJ true) ((IncC) true) ((UVT) ≫ (ρ_ (PJ true).Xo).hom) :=
  readsL₂_comp_rightUnitor_one (PJ true) (Fine.readsL₂_restrict_incl _ ((VL) true).incl ((VL) true).incl_iso (UVT)
    (UVTi) (HLt) (HRt))

/-- **The vacuum of the left probe is read as the range projection of the reading of the letter of its vacuum lift**
at the matching cut. -/
theorem cellVacE_reads_false :
    Detectors.PaddingPresentations.ReadsL₂ (PJ false) (PJ false) ((VacE) false)
      (adjC ((UVF) ≫ (ρ_ (PJ false).Xo).hom) ≫ ((UVF) ≫ (ρ_ (PJ false).Xo).hom)) :=
  (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (PJ false) (PJ false) φ
      (adjC ((UVF) ≫ (ρ_ (PJ false).Xo).hom) ≫ ((UVF) ≫ (ρ_ (PJ false).Xo).hom)))
    (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      false)).mp
    (readsL₂_rangeProj (PR := VPf) (P := PJ false) (i := (IncC) false) (u := (UVF) ≫ (ρ_ (PJ false).Xo).hom)
      (cellVacIncC_reads_false M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw))

/-- **The vacuum of the mirror probe is read as the range projection of the reading of the letter of its vacuum
lift** at the matching cut. -/
theorem cellVacE_reads_true :
    Detectors.PaddingPresentations.ReadsL₂ (PJ true) (PJ true) ((VacE) true)
      (adjC ((UVT) ≫ (ρ_ (PJ true).Xo).hom) ≫ ((UVT) ≫ (ρ_ (PJ true).Xo).hom)) :=
  (congrArg (fun φ => Detectors.PaddingPresentations.ReadsL₂ (PJ true) (PJ true) φ
      (adjC ((UVT) ≫ (ρ_ (PJ true).Xo).hom) ≫ ((UVT) ≫ (ρ_ (PJ true).Xo).hom)))
    (cellLastι_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)).mp
    (readsL₂_rangeProj (PR := VPt) (P := PJ true) (i := (IncC) true) (u := (UVT) ≫ (ρ_ (PJ true).Xo).hom)
      (cellVacIncC_reads_true M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw))

/-! ### The passages of the vacuum lifts through the probes -/

without_info_trees
variable (A : Bool → BimCat (cornerRefFrobenius hV))
  (a : ∀ b, A b ⟶ SymPlGH.Decision.Spaces.Words.real (ReadWords.extRead (actc) (Shc).read) ((DW) b))
  (ha : ∀ b, a b ≫ BimCat.bimMonoidalDagger.adjoint (a b) = 𝟙 (A b))
  (habs : ∀ b, (BimCat.bimMonoidalDagger.adjoint (a b) ≫ a b) ▷ ReadWords.extRead (actc) (Shc).read (Sum.inr (LetM)) =
    𝟙 _)

include ha habs in
/-- **The passage of the vacuum lift of the mirror probe through a probe is read** by the presentations of the lift
and of the probe as `(u ⊗ 1) T (1 ⊗ u^*)`, for any reading `T` of its corner value by the presentations of the
matching corners of the cuts (`cellLiftLetter_reads`). -/
theorem cellVacLetter_reads_true (c : Bool)
    {T : Matrix ((PJ c).Xo.ι × (PJ1 true).Xo.ι) ((PJ1 true).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV (presPow O.res hV ((ExtC).side true) (PJ true) (PCo true) ((VL) true).n) (PCo c)
      (VCut true c) T) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c) (VPt)) ((VFam).letters true (.inr (.inl c))).map
      (((UVT) ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T ≫
        ((PJ c).Xo ◁ adjC (UVT))) :=
  cellLiftLetter_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (side := id) (VL) (VFix) (Law) A a ha habs true c (UVT) (UVTi) (HLt) (HRt) hT

include ha habs in
/-- **The passage of the vacuum lift of the left probe through a probe is read** by the presentations of the lift and
of the probe as `(u ⊗ 1) T (1 ⊗ u^*)`, for any reading `T` of its corner value by the presentations of the matching
corners of the cuts (`cellLiftLetter_reads`). -/
theorem cellVacLetter_reads_false (c : Bool)
    {T : Matrix ((PJ c).Xo.ι × (PJ1 false).Xo.ι) ((PJ1 false).Xo.ι × (PJ c).Xo.ι) ℂ}
    (hT : ReadsMix O.res hV (presPow O.res hV ((ExtC).side false) (PJ false) (PCo false) ((VL) false).n) (PCo c)
      (VCut false c) T) :
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ c))
      (Detectors.PaddingPresentations.tensor (PJ c) (VPf)) ((VFam).letters false (.inr (.inl c))).map
      (((UVF) ▷ (PJ c).Xo) ≫ SymPlGH.Evaluation.Frames.Coord.ofMat (X := _ ⊗ _) (Y := _ ⊗ _) T ≫
        ((PJ c).Xo ◁ adjC (UVF))) :=
  cellLiftLetter_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
    (side := id) (VL) (VFix) (Law) A a ha habs false c (UVF) (UVFi) (HLf) (HRf) hT

end SymPlGH.Evaluation.Odd.Record
