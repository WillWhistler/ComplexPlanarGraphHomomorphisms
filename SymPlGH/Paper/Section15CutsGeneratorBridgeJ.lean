module

public import SymPlGH.Paper.Section15CutsGeneratorsMatrixReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerBlock
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLiftCornerAnchor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeSep
public import SymPlGH.Evaluation.Odd.Record.PairReadLactDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeCorner
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPDDReads
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbePinCut

/-!
# Lemma 15.72(iii): the matrix range embedding `J` of the two-letter string at the copied point pair

At the cell, the test of the two-letter part of the side `b` is the realization `E` of the total-zero pair `P_DD` on
the square `P_b (P_b 𝟙)` of the probe (`twoLetterPartHom`); its reading at the copied point pair `o` is `P_o`
(`blockPo`, the block of `pairReadAll`). The gauge `T = (u ⊗ u)(1 ⊗ ρ⁻¹) ι` of the square `D D` of the cut probe into
the realization of the two-letter word (`gaugeT`) is an isometry, and its reading at `o` is the matrix `J`
(`twoLetterCornerJ`, `twoLetterStringJ` on the coordinates of the string `F_b F_b`, `recordJ` on those of the record word).

* `gaugeT_iso`, `gaugeT_actual`: `T T^* = 1`, and `T` is actual.
* `cellRead_id_DD`: the identity of `D D` reads as the position indicator of its side, which is one at `o`; so
  **`Jᴴ J = 1`** (`twoLetterCornerJ_iso`, `stringJ_iso`, `recordJ_iso`).
* `gcut_gaugeT`: the gauge carries the cut `g` of `P_DD` to the test, `g T = T E` (Lemma 15.16, the descent);
  `extHom_gcut_false`, `extHom_gcut_true`: on the base words `g` is the opened `P_DD`; so **`P_o J = J G`**,
  `G = P_{F_b F_b}` the part of grade zero of the two-letter string (`blockPo_cornerJ`, `pairReadAll_stringJ`,
  `pairReadAll_recordJ`).
* `gaugeT_adj_comp_E`: `T^* T E = l(p) E`, the test lives under the position; so **`P_o J Jᴴ = P_o`**
  (`blockPo_cornerJ_cornerJ_adj`) and **`P_o = J G Jᴴ`** (`pairReadAll_eq_stringJ`, `pairReadAll_eq_recordJ`).

Paper: Lemmas 15.16, 15.17, 15.29, 15.72(iii); step 15.p.9.cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY Notation.EWY Notation.crComp
  Notation.crId_crAppHom_etc Notation.crWord Notation.UReal Notation.crLetterY Notation.AWY Notation.T0Y

set_option hygiene false in
local notation "uWY" => cellGaugeW Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "PbY" => fun b : Bool => ((ExtCY).side b).probe.obj

set_option hygiene false in
local notation "DWY" => cellCutLetW Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotR

/-- **The gauge of the square of the cut probe into the realization of the two-letter word**:
`T = (u ⊗ u) (1 ⊗ ρ⁻¹) ι`. -/
def gaugeT (b : Bool) : ((DWY) b ⊗ (DWY) b) ⟶ (ExtCY).wordObj ((AlphY).rword (Y.twoLetterWord b)) :=
  ((uWY) b ⊗ₘ (uWY) b) ≫ ((PbY) b ◁ (ρ_ ((PbY) b)).inv) ≫ (AlphY).rincl (Y.twoLetterWord b)

/-- **The gauge of the square of the cut probe is an isometry**: `T T^* = 1`. -/
theorem gaugeT_iso (b : Bool) : Y.gaugeT b ≫ (EDagY).adjoint (Y.gaugeT b) = 𝟙 _ := by
  have hu := cellGaugeW_iso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b
  have hI : (AlphY).rincl (Y.twoLetterWord b) ≫ (EDagY).adjoint ((AlphY).rincl (Y.twoLetterWord b)) = 𝟙 _ :=
    (AlphY).rincl_iso (Y.twoLetterWord b)
  unfold gaugeT
  rw [(EDagY).adjoint_comp, (EDagY).adjoint_comp, SymPlGH.Tensor.Symmetry.adjoint_tensorHom',
    (EDagY).adjoint_whiskerLeft, LiftDagger.adjoint_rightUnitor_inv]
  simp only [Category.assoc]
  erw [reassoc_of% hI]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom, hu, MonoidalCategory.id_tensorHom_id]
theorem cellGaugeW_actualY (b : Bool) : (uWY) b ∈ (EActY).actual := by
  cases b
  · exact cellGaugeW_actual_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  · exact cellGaugeW_actual_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- The gauge of the square of the cut probe is actual. -/
theorem gaugeT_actual (b : Bool) : Y.gaugeT b ∈ (EActY).actual := by
  have hr : (ρ_ ((PbY) b)).inv ∈ (EActY).actual := by
    have h := (EActY).adjoint_mem ((EActY).rightUnitor_mem ((PbY) b))
    have e : (EDagY).adjoint (ρ_ ((PbY) b)).hom = (ρ_ ((PbY) b)).inv := by
      rw [← LiftDagger.adjoint_rightUnitor_inv, (EDagY).adjoint_adjoint]
    rwa [e] at h
  unfold gaugeT
  exact (EActY).comp_mem (actual_tensorHom_mem (EActY) (Y.cellGaugeW_actualY b) (Y.cellGaugeW_actualY b))
    ((EActY).comp_mem ((EActY).whiskerLeft_mem _ hr) ((AlphY).rincl_actual (Y.twoLetterWord b)))

set_option hygiene false in
local notation "hostY" => Y.M.leftSide.shoreHost Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
  (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (Y.M.outerFamily.sort_slotAt (sort := Y.O.sort) true Y.lastSlotR)

theorem extHom_id_DD_false :
    ReadWords.extHom (fun a => ((RngY) a).j) (𝟙 ((DWY) false ⊗ (DWY) false)) =
      lact (ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) false).pos) _ := by
  apply InducedCategory.hom_ext
  rw [Y.extHom_pos_false]
  have hc := Fine.cut_tensor_cut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL
    (cpass_whole Y.O.res Y.M.DL) (hostY).k (hostY).kiso (hostY).krange (hostY).hpA
  change BimCat.adj (((hostY).k ≫ 𝟙 _) ⊗ₘ ((hostY).k ≫ 𝟙 _)) ≫ 𝟙 _ ≫ (((hostY).k ≫ 𝟙 _) ⊗ₘ ((hostY).k ≫ 𝟙 _)) = _
  simp only [Category.comp_id, Category.id_comp]
  rw [show BimCat.adj ((hostY).k ⊗ₘ (hostY).k) = BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k from
    SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _, hc]
  rfl

set_option hygiene false in
local notation "hostRY" => Y.M.rightSide.shoreHost Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
  (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (Y.M.outerFamily.sort_slotAt (sort := Y.O.sort) false Y.lastSlotL)

theorem extHom_id_DD_true :
    ReadWords.extHom (fun a => ((RngY) a).j) (𝟙 ((DWY) true ⊗ (DWY) true)) =
      lact (ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) true).pos) _ := by
  apply InducedCategory.hom_ext
  rw [Y.extHom_pos_true]
  have hc := Fine.cut_tensor_cut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DR
    (cpass_whole Y.O.res Y.M.DR) (hostRY).k (hostRY).kiso (hostRY).krange (hostRY).hpA
  change BimCat.adj (((hostRY).k ≫ 𝟙 _) ⊗ₘ ((hostRY).k ≫ 𝟙 _)) ≫ 𝟙 _ ≫
    (((hostRY).k ≫ 𝟙 _) ⊗ₘ ((hostRY).k ≫ 𝟙 _)) = _
  simp only [Category.comp_id, Category.id_comp]
  rw [show BimCat.adj ((hostRY).k ⊗ₘ (hostRY).k) = BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k from
    SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _, hc]
  rfl

theorem extHom_pos_actual (b : Bool) : ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) b).pos ∈
    (cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite).actual := by
  cases b
  · rw [Y.extHom_pos_false]
    exact cellOpenedAct_posUnitCell Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotR
      Y.lastSlotR_spec
  · rw [Y.extHom_pos_true]
    exact cellOpenedAct_posUnitCellL Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec

/-- The position indicator of the side `b` at the last two slots. -/
abbrev sidePtInd (b : Bool) : S.outer.Tup (Fine.lastTwo Y.O.sort) → ℂ :=
  match b with
  | false => Y.rightPtInd
  | true => Y.leftPtInd

/-- **The identity of the square of the cut probe reads as the position indicator** of its side. -/
theorem cellRead_id_DD (b : Bool) :
    (CRc) (𝟙 ((DWY) b ⊗ (DWY) b)) = Matrix.diagonal (Y.sidePtInd b) ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) ((BWY) (.tensor ((DWY) b) ((DWY) b))))
        (Fine.wordTy (YB) ((BWY) (.tensor ((DWY) b) ((DWY) b)))) ℂ) := by
  unfold cellRead
  cases b
  · rw [Y.extHom_id_DD_false]
    have hpe := Y.cellRead_pos_false
    unfold cellRead at hpe
    exact pairRead_lact_diag (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
      (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (Y.extHom_pos_actual false) hpe _
  · rw [Y.extHom_id_DD_true]
    have hpe := Y.cellRead_pos_true
    unfold cellRead at hpe
    exact pairRead_lact_diag (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
      (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) (Y.extHom_pos_actual true) hpe _

/-- The position indicators of both sides are one at the copied point pair of the cell. -/
theorem sidePtInd_cellPt (b : Bool) : Y.sidePtInd b (T0Y) = 1 := by
  have h := pairTup_indicator (S := S)
    (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec) (T0Y)
    S.charts.left.referenceClass S.charts.right.referenceClass
  have hx : cellPt Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec =
      pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)
        (S.charts.left.referenceClass, S.charts.right.referenceClass) := rfl
  simp only [hx, ↓reduceIte] at h
  cases b <;> simp only [sidePtInd, rightPtInd, leftPtInd] <;> split_ifs at h ⊢ <;> simp_all

/-- **The matrix range embedding `J` at the copied point pair**: the block at `o` of the reading of the gauge
`T = (u ⊗ u)(1 ⊗ ρ⁻¹) ι` of the square of the cut probe into the realization of the two-letter word. -/
def twoLetterCornerJ (b : Bool) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b))) (Fine.wordTy (YB) ((BWY) (.tensor ((DWY) b) ((DWY) b)))) ℂ :=
  Matrix.of fun x y => (CRc) (Y.gaugeT b) (T0Y, x) (T0Y, y)

set_option maxHeartbeats 1600000 in
/-- **`J` is an isometry**: `Jᴴ J = 1`. -/
theorem twoLetterCornerJ_iso (b : Bool) : (Y.twoLetterCornerJ b)ᴴ * Y.twoLetterCornerJ b = 1 := by
  have hT := Y.gaugeT_actual b
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hT
  ext x y
  have e := cellRead_comp_pt Y hT ((EActY).adjoint_mem hT) (T0Y) x y
  rw [Y.gaugeT_iso b, Y.cellRead_id_DD b, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq,
    Y.sidePtInd_cellPt b, one_mul] at e
  rw [Matrix.mul_apply, e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hA]
  rfl

set_option hygiene false in
local notation "pDLY" => cpass_whole Y.O.res Y.M.DL

set_option hygiene false in
local notation "cutL" => pairCut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL (pDLY)
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (pDLY) (pDLY)) (hostY).k
  (Y.M.leftPDD Y.d).hom

set_option hygiene false in
local notation "PreY" => pairPreCell Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.lastSlotL Y.lastSlotR

theorem cut_gaugeT_false :
    (InducedCategory.homMk (cutL) : (DWY) false ⊗ (DWY) false ⟶ (DWY) false ⊗ (DWY) false) ≫
        ((uWY) false ⊗ₘ (uWY) false) ≫ ((PbY) false ◁ (ρ_ ((PbY) false)).inv) =
      ((uWY) false ⊗ₘ (uWY) false) ≫ ((PbY) false ◁ (ρ_ ((PbY) false)).inv) ≫ (Y.twoLetterPartHom false).hom := by
  have hq := cellPDDE_false_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hg := Y.M.leftSide.hostComm₂_cutPair (Y.M.leftPDD Y.d) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (Y.M.outerFamily.slotAt Y.O.sort true Y.lastSlotR) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (Y.M.outerFamily.sort_slotAt true Y.lastSlotR)
    (cellPDDMat_natural Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.d Y.lastSlotL Y.lastSlotR false)
  have hd := ((PreY).toShores.sh false).S.G.gauge₂_descend₂ ((PreY).toShores.sh false).S.he hg
  change _ = _ ≫ _ ≫ (Y.twoLetterPartHom false).hom
  rw [show (Y.twoLetterPartHom false).hom = _ from hq]
  simp only [Category.assoc]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  ext1
  rw [EndAlgebra.FrobeniusProbe.SeedData.gauge₂] at hd
  simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, MonoidalCategory.tensorHom_def']
  exact hd

set_option hygiene false in
local notation "cutR" => pairCut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DR (cpass_whole Y.O.res Y.M.DR)
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (cpass_whole Y.O.res Y.M.DR)
    (cpass_whole Y.O.res Y.M.DR)) (hostRY).k (Y.M.rightPDD Y.d).hom

theorem cut_gaugeT_true :
    (InducedCategory.homMk (cutR) : (DWY) true ⊗ (DWY) true ⟶ (DWY) true ⊗ (DWY) true) ≫
        ((uWY) true ⊗ₘ (uWY) true) ≫ ((PbY) true ◁ (ρ_ ((PbY) true)).inv) =
      ((uWY) true ⊗ₘ (uWY) true) ≫ ((PbY) true ◁ (ρ_ ((PbY) true)).inv) ≫ (Y.twoLetterPartHom true).hom := by
  have hq := cellPDDE_true_eq Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have hg := Y.M.rightSide.hostComm₂_cutPair (Y.M.rightPDD Y.d) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (Y.M.outerFamily.slotAt Y.O.sort false Y.lastSlotL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (Y.M.outerFamily.sort_slotAt false Y.lastSlotL)
    (cellPDDMat_natural Y.M Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.d Y.lastSlotL Y.lastSlotR true)
  have hd := ((PreY).toShores.sh true).S.G.gauge₂_descend₂ ((PreY).toShores.sh true).S.he hg
  change _ = _ ≫ _ ≫ (Y.twoLetterPartHom true).hom
  rw [show (Y.twoLetterPartHom true).hom = _ from hq]
  simp only [Category.assoc]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  ext1
  rw [EndAlgebra.FrobeniusProbe.SeedData.gauge₂] at hd
  simp only [InducedCategory.comp_hom, ReadWords.tensorHom_hom, MonoidalCategory.tensorHom_def']
  exact hd

/-- **The cut of the total-zero pair of the side `b` on the square of its cut probe.** -/
def gcut : ∀ b : Bool, ((DWY) b ⊗ (DWY) b) ⟶ ((DWY) b ⊗ (DWY) b)
  | false => InducedCategory.homMk (cutL)
  | true => InducedCategory.homMk (cutR)

/-- **The gauge carries the cut of the total-zero pair to the realized test**: `g T = T E`. -/
theorem gcut_gaugeT (b : Bool) :
    Y.gcut b ≫ Y.gaugeT b = Y.gaugeT b ≫ (AlphY).realize (Y.twoLetterPartHom b).hom := by
  have hI : (AlphY).rincl (Y.twoLetterWord b) ≫ (EDagY).adjoint ((AlphY).rincl (Y.twoLetterWord b)) = 𝟙 _ :=
    (AlphY).rincl_iso (Y.twoLetterWord b)
  unfold gaugeT Detectors.Alpha.Realized.realize
  simp only [Category.assoc]
  erw [reassoc_of% hI]
  cases b
  · have h := congrArg (· ≫ (AlphY).rincl (Y.twoLetterWord false)) Y.cut_gaugeT_false
    simp only [Category.assoc] at h
    exact h
  · have h := congrArg (· ≫ (AlphY).rincl (Y.twoLetterWord true)) Y.cut_gaugeT_true
    simp only [Category.assoc] at h
    exact h

set_option hygiene false in
local notation "BaseRd" => jointRead Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M)
  (rightFine Y.M Y.xfer) Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
  (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
  (cpass_whole Y.O.res Y.M.DR)

set_option hygiene false in
local notation "pmL" => pairMap Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL (pDLY)
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (pDLY) (pDLY))
  (Y.M.leftPDD Y.d).hom

/-- **The transport of the cut test to the base words**: `extHom (g T) = H extHom T`, `H` the pair map of `P_DD`. -/
theorem extHom_gcut_false :
    ReadWords.extHom (fun a => ((RngY) a).j) (Y.gcut false ≫ Y.gaugeT false) =
      (InducedCategory.homMk (pmL) : @Quiver.Hom (ReadWords.Words (BaseRd)) _
        ((BWY) (((DWY) false ⊗ (DWY) false : EWY))) ((BWY) (((DWY) false ⊗ (DWY) false : EWY)))) ≫
        ReadWords.extHom (fun a => ((RngY) a).j) (Y.gaugeT false) := by
  have hc := Fine.cut_tensor_cut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DL
    (cpass_whole Y.O.res Y.M.DL) (hostY).k (hostY).kiso (hostY).krange (hostY).hpA
  have hiso : ((hostY).k ⊗ₘ (hostY).k) ≫ BimCat.adj ((hostY).k ⊗ₘ (hostY).k) = 𝟙 _ := by
    rw [show BimCat.adj ((hostY).k ⊗ₘ (hostY).k) = BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k from
      SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _,
      MonoidalCategory.tensorHom_comp_tensorHom]
    erw [(hostY).kiso]
    exact MonoidalCategory.id_tensorHom_id _ _
  have hadj : BimCat.adj ((hostY).k ⊗ₘ (hostY).k) = BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k :=
    SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _
  have eJ : ReadWords.extJ (fun a => ((RngY) a).j) (.tensor ((DWY) false) ((DWY) false)) =
      ((hostY).k ≫ 𝟙 _) ⊗ₘ ((hostY).k ≫ 𝟙 _) := rfl
  have eg : (Y.gcut false).hom = ((hostY).k ⊗ₘ (hostY).k) ≫ (pmL) ≫
      (BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k) := rfl
  apply InducedCategory.hom_ext
  simp only [ReadWords.extHom, InducedCategory.comp_hom, InducedCategory.homMk_hom, eg]
  erw [eJ]
  have hadj' : BimCat.bimMonoidalDagger.adjoint ((hostY).k ⊗ₘ (hostY).k) =
      BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k := hadj
  have hiso' : ((hostY).k ⊗ₘ (hostY).k) ≫ (BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k) = 𝟙 _ := by
    rw [← hadj]; exact hiso
  simp only [Category.comp_id]
  erw [hadj']
  simp only [Category.assoc]
  have hP : unitLeft (hostY).p _ ≫ (pmL) ≫ (BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k) =
      (pmL) ≫ (BimCat.adj (hostY).k ⊗ₘ BimCat.adj (hostY).k) := by
    rw [reassoc_of% (unitLeft_natural (hostY).p (pmL)), ← hc, Category.assoc, hiso',
      Category.comp_id]
  erw [reassoc_of% hc, reassoc_of% hP]

/-- **The total-zero pair of the side `b` on the base coordinates of the square of its cut probe.** -/
def pddOn (b : Bool) : Matrix (Fine.wordTy (YB) ((BWY) (((DWY) b ⊗ (DWY) b : EWY))))
    (Fine.wordTy (YB) ((BWY) (((DWY) b ⊗ (DWY) b : EWY)))) ℂ :=
  match b with
  | false => fun x y => (Y.M.leftPDD Y.d).P x y
  | true => fun x y => (Y.M.rightPDD Y.d).P x y

open scoped Notation.BBY Notation.PcY Notation.passcY in
set_option maxHeartbeats 1600000 in
/-- **The reading of the cut test carried by the gauge**: `CR (g T) = CR T · (1 ⊗ P_DD)`. -/
theorem cellRead_gcut_gaugeT_false :
    (CRc) (Y.gcut false ≫ Y.gaugeT false) =
      (CRc) (Y.gaugeT false) * ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        Y.pddOn false) := by
  have mem := (jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive Y.conj
    Y.keep Y.roots).bank_opening Y.O.sort (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (leftPDD_mem Y.M Y.xfer Y.d)
  have hF := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _ (Y.gaugeT_actual false)
  unfold cellRead
  rw [Y.extHom_gcut_false]
  refine Fine.pairRead_eq (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) ?_
  refine Fine.PairReads.comp ?_ (Fine.pairReads_pairRead hF)
  have h1 := Fine.pairReads_wordHom (BBY) (R := Y.O.res) (hV := corner_one Y.O.res) (hp := one_mem_refAlg' Y.O.res) (pass := passcY)
    (u := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false)))
    (v := .tensor (.letter (Sum.inr false)) (.letter (Sum.inr false))) (Y.M.leftPDD Y.d).hom mem
  convert h1 using 1
  · rfl
  · rfl
  · apply InducedCategory.hom_ext
    rw [InducedCategory.homMk_hom, InducedCategory.homMk_hom, wordIso_letters_hom, wordIso_letters_inv]
    rfl
  · rfl

/-- **The reading `P_o` of the test of the two-letter part at the copied point pair.** -/
def blockPo (b : Bool) :=
  Fine.pointBlock (T0Y) ((CRc) ((AlphY).realize (Y.twoLetterPartHom b).hom))

theorem twoLetterCornerJ_eq_pointBlock (b : Bool) : Y.twoLetterCornerJ b = Fine.pointBlock (T0Y) ((CRc) (Y.gaugeT b)) := rfl

set_option maxHeartbeats 1600000 in
/-- **`J` intertwines the total-zero pair with the reading of the test**: `P_o J = J P_DD` (left side). -/
theorem blockPo_cornerJ_false : Y.blockPo false * Y.twoLetterCornerJ false = Y.twoLetterCornerJ false * Y.pddOn false := by
  have hT := Y.gaugeT_actual false
  have hE : (AlphY).realize (Y.twoLetterPartHom false).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (Y.twoLetterPartHom_actual false)
  have h1 := congrArg (CRc) (Y.gcut_gaugeT false)
  rw [Y.cellRead_gcut_gaugeT_false] at h1
  have h2 := congrArg (Fine.pointBlock (T0Y)) h1
  rw [Fine.pointBlock_mul_one_kron] at h2
  rw [Y.twoLetterCornerJ_eq_pointBlock, h2]
  ext x y
  rw [Fine.pointBlock_apply, cellRead_comp_pt Y hT hE (T0Y) x y, Matrix.mul_apply]
  rfl

set_option hygiene false in
local notation "pmR" => pairMap Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DR (cpass_whole Y.O.res Y.M.DR)
  (passesCarrier_tensor Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) _ _ (cpass_whole Y.O.res Y.M.DR)
    (cpass_whole Y.O.res Y.M.DR)) (Y.M.rightPDD Y.d).hom

/-- **The transport of the cut test to the base words**: `extHom (g T) = H extHom T`, `H` the pair map of `P_DD`. -/
theorem extHom_gcut_true :
    ReadWords.extHom (fun a => ((RngY) a).j) (Y.gcut true ≫ Y.gaugeT true) =
      (InducedCategory.homMk (pmR) : @Quiver.Hom (ReadWords.Words (BaseRd)) _
        ((BWY) (((DWY) true ⊗ (DWY) true : EWY))) ((BWY) (((DWY) true ⊗ (DWY) true : EWY)))) ≫
        ReadWords.extHom (fun a => ((RngY) a).j) (Y.gaugeT true) := by
  have hc := Fine.cut_tensor_cut Y.O.res (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) Y.M.DR
    (cpass_whole Y.O.res Y.M.DR) (hostRY).k (hostRY).kiso (hostRY).krange (hostRY).hpA
  have hiso : ((hostRY).k ⊗ₘ (hostRY).k) ≫ BimCat.adj ((hostRY).k ⊗ₘ (hostRY).k) = 𝟙 _ := by
    rw [show BimCat.adj ((hostRY).k ⊗ₘ (hostRY).k) = BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k from
      SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _,
      MonoidalCategory.tensorHom_comp_tensorHom]
    erw [(hostRY).kiso]
    exact MonoidalCategory.id_tensorHom_id _ _
  have hadj : BimCat.adj ((hostRY).k ⊗ₘ (hostRY).k) = BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k :=
    SymPlGH.Tensor.Symmetry.adjoint_tensorHom' (d := BimCat.bimMonoidalDagger) _ _
  have eJ : ReadWords.extJ (fun a => ((RngY) a).j) (.tensor ((DWY) true) ((DWY) true)) =
      ((hostRY).k ≫ 𝟙 _) ⊗ₘ ((hostRY).k ≫ 𝟙 _) := rfl
  have eg : (Y.gcut true).hom = ((hostRY).k ⊗ₘ (hostRY).k) ≫ (pmR) ≫
      (BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k) := rfl
  apply InducedCategory.hom_ext
  simp only [ReadWords.extHom, InducedCategory.comp_hom, InducedCategory.homMk_hom, eg]
  erw [eJ]
  have hadj' : BimCat.bimMonoidalDagger.adjoint ((hostRY).k ⊗ₘ (hostRY).k) =
      BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k := hadj
  have hiso' : ((hostRY).k ⊗ₘ (hostRY).k) ≫ (BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k) = 𝟙 _ := by
    rw [← hadj]; exact hiso
  simp only [Category.comp_id]
  erw [hadj']
  simp only [Category.assoc]
  have hP : unitLeft (hostRY).p _ ≫ (pmR) ≫ (BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k) =
      (pmR) ≫ (BimCat.adj (hostRY).k ⊗ₘ BimCat.adj (hostRY).k) := by
    rw [reassoc_of% (unitLeft_natural (hostRY).p (pmR)), ← hc, Category.assoc, hiso',
      Category.comp_id]
  erw [reassoc_of% hc, reassoc_of% hP]

open scoped Notation.BBY Notation.PcY Notation.passcY in
set_option maxHeartbeats 1600000 in
/-- **The reading of the cut test carried by the gauge**: `CR (g T) = CR T · (1 ⊗ P_DD)`. -/
theorem cellRead_gcut_gaugeT_true :
    (CRc) (Y.gcut true ≫ Y.gaugeT true) =
      (CRc) (Y.gaugeT true) * ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        Y.pddOn true) := by
  have mem := (jointFrameData Y.M Y.xfer (mirrorR1 Y.M) (mirrorRv Y.M) (rightFine Y.M Y.xfer) Y.positive Y.conj
    Y.keep Y.roots).bank_opening Y.O.sort (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (rightPDD_mem Y.M Y.xfer Y.d)
  have hF := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _ (Y.gaugeT_actual true)
  unfold cellRead
  rw [Y.extHom_gcut_true]
  refine Fine.pairRead_eq (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) ?_
  refine Fine.PairReads.comp ?_ (Fine.pairReads_pairRead hF)
  have h1 := Fine.pairReads_wordHom (BBY) (R := Y.O.res) (hV := corner_one Y.O.res) (hp := one_mem_refAlg' Y.O.res) (pass := passcY)
    (u := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true)))
    (v := .tensor (.letter (Sum.inr true)) (.letter (Sum.inr true))) (Y.M.rightPDD Y.d).hom mem
  convert h1 using 1
  · rfl
  · rfl
  · apply InducedCategory.hom_ext
    rw [InducedCategory.homMk_hom, InducedCategory.homMk_hom, wordIso_letters_hom, wordIso_letters_inv]
    rfl
  · rfl

set_option maxHeartbeats 1600000 in
/-- **`J` intertwines the total-zero pair with the reading of the test**: `P_o J = J P_DD` (right side). -/
theorem blockPo_cornerJ_true : Y.blockPo true * Y.twoLetterCornerJ true = Y.twoLetterCornerJ true * Y.pddOn true := by
  have hT := Y.gaugeT_actual true
  have hE : (AlphY).realize (Y.twoLetterPartHom true).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (Y.twoLetterPartHom_actual true)
  have h1 := congrArg (CRc) (Y.gcut_gaugeT true)
  rw [Y.cellRead_gcut_gaugeT_true] at h1
  have h2 := congrArg (Fine.pointBlock (T0Y)) h1
  rw [Fine.pointBlock_mul_one_kron] at h2
  rw [Y.twoLetterCornerJ_eq_pointBlock, h2]
  ext x y
  rw [Fine.pointBlock_apply, cellRead_comp_pt Y hT hE (T0Y) x y, Matrix.mul_apply]
  rfl

/-- **`J` intertwines the total-zero pair with the reading of the test**: `P_o J = J P_DD`. -/
theorem blockPo_cornerJ (b : Bool) : Y.blockPo b * Y.twoLetterCornerJ b = Y.twoLetterCornerJ b * Y.pddOn b := by
  cases b
  · exact Y.blockPo_cornerJ_false
  · exact Y.blockPo_cornerJ_true

/-- The base coordinates of the square of the cut probe are the pairs of fine labels of its side. -/
def baseDDEquiv : ∀ b : Bool, Fine.wordTy (YB) ((BWY) (((DWY) b ⊗ (DWY) b : EWY))) ≃
    Paper.Section15Steps.fineWire Y.d b × Paper.Section15Steps.fineWire Y.d b
  | false => Equiv.refl _
  | true => Equiv.refl _

theorem pddOn_apply (b : Bool) (x y : Fine.wordTy (YB) ((BWY) (((DWY) b ⊗ (DWY) b : EWY)))) :
    Y.pddOn b x y = Y.d.totalZeroPair b (Y.baseDDEquiv b x) (Y.baseDDEquiv b y) := by
  cases b
  · rfl
  · exact congrFun (congrFun (Y.d.totalZeroPair_map_star true) _) _

/-- **The reading at the copied point pair of the test of the two-letter part is `P_o`.** -/
theorem pairReadAll_twoLetter_block (b : Bool) :
    (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)) = Y.blockPo b :=
  rfl

/-- **The matrix range embedding `J` of the two-letter string at the copied point pair** (Lemma 15.72(iii)): the
coordinates of the string `F_b F_b` carried isometrically into the coordinates of the base word of the test. -/
def twoLetterStringJ (b : Bool) :
    Matrix (Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b))) (Paper.Section15Steps.stringWire Y.d [(b, false), (b, false)])
      ℂ :=
  Matrix.of fun x y => Y.twoLetterCornerJ b x ((Y.baseDDEquiv b).symm (Paper.Section15Steps.labelPairEquiv Y.d b y))

/-- **`J` is an isometry**: `Jᴴ J = 1`. -/
theorem stringJ_iso (b : Bool) : (Y.twoLetterStringJ b)ᴴ * Y.twoLetterStringJ b = 1 := by
  ext x y
  have h := congrFun (congrFun (Y.twoLetterCornerJ_iso b) ((Y.baseDDEquiv b).symm (Paper.Section15Steps.labelPairEquiv Y.d b x)))
    ((Y.baseDDEquiv b).symm (Paper.Section15Steps.labelPairEquiv Y.d b y))
  rw [Matrix.mul_apply] at h ⊢
  simp only [twoLetterStringJ, Matrix.conjTranspose_apply, Matrix.of_apply] at h ⊢
  rw [h]
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The reading of the test at the copied point pair is `J G Jᴴ` on the range of `J`**: `P_o J = J G`, with
`G = P_{F_b F_b}` the part of grade zero of the two-letter string (Lemmas 15.16, 15.29; Lemma 15.72(iii)). -/
theorem pairReadAll_stringJ (b : Bool) :
    (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)) * Y.twoLetterStringJ b =
      Y.twoLetterStringJ b * Paper.Section15Steps.gradeZeroProj Y.d [(b, false), (b, false)] := by
  rw [Y.pairReadAll_twoLetter_block, ← totalZeroPair_eq_gradeZeroProj_twoLetter Y.d b]
  ext x y
  have h := congrFun (congrFun (Y.blockPo_cornerJ b) x)
    ((Y.baseDDEquiv b).symm (Paper.Section15Steps.labelPairEquiv Y.d b y))
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [twoLetterStringJ, Matrix.of_apply, Matrix.submatrix_apply]
  refine h.trans (Fintype.sum_equiv ((Paper.Section15Steps.labelPairEquiv Y.d b).trans (Y.baseDDEquiv b).symm).symm
    _ _ fun j => ?_)
  rw [Y.pddOn_apply]
  simp

theorem cellGaugeW_rangeY (b : Bool) :
    (EDagY).adjoint ((uWY) b) ≫ (uWY) b = unitLeft ((UReal) b).pos ((PbY) b) := by
  cases b
  · exact cellGaugeW_range_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  · exact cellGaugeW_range_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

/-- **The range of the gauge carries the test**: `T^* T E = l(p) E`, the realized test lives under the position. -/
theorem gaugeT_adj_comp_E (b : Bool) :
    (EDagY).adjoint (Y.gaugeT b) ≫ Y.gaugeT b ≫ (AlphY).realize (Y.twoLetterPartHom b).hom =
      lact ((UReal) b).pos _ ≫ (AlphY).realize (Y.twoLetterPartHom b).hom := by
  have hI : (AlphY).rincl (Y.twoLetterWord b) ≫ (EDagY).adjoint ((AlphY).rincl (Y.twoLetterWord b)) = 𝟙 _ :=
    (AlphY).rincl_iso (Y.twoLetterWord b)
  have hU := adjoint_tensor_comp_eq_unitLeft (EDagY) (cellUnitReal_pos Y b).2 ((uWY) b) ((uWY) b)
    (cellUnitReal_commutes Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b b) (Y.cellGaugeW_rangeY b) (Y.cellGaugeW_rangeY b)
  unfold gaugeT Detectors.Alpha.Realized.realize
  rw [(EDagY).adjoint_comp, (EDagY).adjoint_comp, (EDagY).adjoint_whiskerLeft, LiftDagger.adjoint_rightUnitor_inv]
  simp only [Category.assoc]
  erw [reassoc_of% hU, reassoc_of% hI]
  have n1 := unitLeft_natural ((UReal) b).pos ((PbY) b ◁ (ρ_ ((PbY) b)).hom)
  have n2 := unitLeft_natural ((UReal) b).pos ((EDagY).adjoint ((AlphY).rincl (Y.twoLetterWord b)))
  rw [← reassoc_of% n1, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]
  erw [← reassoc_of% n2]
  rfl

set_option maxHeartbeats 1600000 in
/-- **The test cut by the position reads as the test times the position indicator.** -/
theorem cellRead_lact_E (b : Bool) :
    (CRc) (lact ((UReal) b).pos _ ≫ (AlphY).realize (Y.twoLetterPartHom b).hom) =
      (CRc) ((AlphY).realize (Y.twoLetterPartHom b).hom) *
        (Matrix.diagonal (Y.sidePtInd b) ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b)))
          (Fine.wordTy (YB) ((CBaseY) (Y.twoLetterWord b))) ℂ)) := by
  have hE : (AlphY).realize (Y.twoLetterPartHom b).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (Y.twoLetterPartHom_actual b)
  have hF := ReadWords.extHom_actual (fun a => ((RngY) a).iso) (fun a => ((RngY) a).proj) _ hE
  have hq := Y.extHom_pos_actual b
  have hpe : (CRc) ((UReal) b).pos = Matrix.diagonal (Y.sidePtInd b) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    cases b
    · exact Y.cellRead_pos_false
    · exact Y.cellRead_pos_true
  unfold cellRead at hpe ⊢
  rw [extHom_lact_comp]
  set A := cellOpenedAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots C finite with hA
  have hlact : lact (ReadWords.extHom (fun a => ((RngY) a).j) ((UReal) b).pos)
      ((BWY) ((ExtCY).wordObj ((AlphY).rword (Y.twoLetterWord b)))) ∈ A.actual := by
    have hli := A.adjoint_mem (A.leftUnitor_mem ((BWY) ((ExtCY).wordObj ((AlphY).rword (Y.twoLetterWord b)))))
    rw [(ReadWords.dagger _ BimCat.bimMonoidalDagger).adjoint_leftUnitor] at hli
    exact A.comp_mem hli (A.comp_mem (A.whiskerRight_mem _ hq) (A.leftUnitor_mem _))
  rw [Fine.pairRead_comp (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hlact hF,
    pairRead_lact_diag (fun s => (Y.O.full s).le) (cellLastTwo_ne Y)
    (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hq hpe _]

set_option maxHeartbeats 1600000 in
/-- **Coverage**: the range of `J` carries the reading of the test, `P_o J Jᴴ = P_o`. -/
theorem blockPo_cornerJ_cornerJ_adj (b : Bool) : Y.blockPo b * (Y.twoLetterCornerJ b * (Y.twoLetterCornerJ b)ᴴ) = Y.blockPo b := by
  have hT := Y.gaugeT_actual b
  have hTa := (EActY).adjoint_mem hT
  have hE : (AlphY).realize (Y.twoLetterPartHom b).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) (Y.twoLetterPartHom_actual b)
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hT
  have h1 := congrArg (CRc) (Y.gaugeT_adj_comp_E b)
  rw [Y.cellRead_lact_E b, ← Category.assoc] at h1
  ext x y
  have h2 := congrFun (congrFun h1 (T0Y, x)) (T0Y, y)
  rw [cellRead_comp_pt Y ((EActY).comp_mem hTa hT) hE (T0Y) x y] at h2
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h2
  rw [Finset.sum_eq_single (T0Y) (fun t _ ht => Finset.sum_eq_zero fun c _ => by
      rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ ht, zero_mul, mul_zero])
    (by simp)] at h2
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq, Y.sidePtInd_cellPt, one_mul, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  rw [Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans h2
  rw [cellRead_comp_pt Y hTa hT (T0Y) c y, Matrix.mul_apply]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [hA]
  rfl

theorem stringJ_mul_adj (b : Bool) : Y.twoLetterStringJ b * (Y.twoLetterStringJ b)ᴴ = Y.twoLetterCornerJ b * (Y.twoLetterCornerJ b)ᴴ := by
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv ((Paper.Section15Steps.labelPairEquiv Y.d b).trans (Y.baseDDEquiv b).symm) _ _
    fun w => rfl

/-- **The reading of the test at the copied point pair is `J G Jᴴ`** (Lemmas 15.16, 15.29; Lemma 15.72(iii)):
`P_o = J P_{F_b F_b} Jᴴ` with `Jᴴ J = 1`. -/
theorem pairReadAll_eq_stringJ (b : Bool) :
    (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)) =
      Y.twoLetterStringJ b * Paper.Section15Steps.gradeZeroProj Y.d [(b, false), (b, false)] * (Y.twoLetterStringJ b)ᴴ := by
  rw [← Y.pairReadAll_stringJ b, Matrix.mul_assoc, Y.stringJ_mul_adj b, Y.pairReadAll_twoLetter_block]
  exact (Y.blockPo_cornerJ_cornerJ_adj b).symm

/-! ### `J` in the coordinates of the record word -/

section Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **`J` in the coordinates of the record word of the test** (Lemma 15.72(iii)). -/
def recordJ (b : Bool) :
    Matrix (WordIdx (X.bendWireDatum E false).letterDim (cellWord Y N R' X E (Y.twoLetterWord b)))
      (Paper.Section15Steps.stringWire Y.d [(b, false), (b, false)]) ℂ :=
  (Y.twoLetterStringJ b).submatrix (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) id

theorem recordJ_iso (b : Bool) : (Y.recordJ N R' X E b)ᴴ * Y.recordJ N R' X E b = 1 := by
  unfold recordJ
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Y.stringJ_iso b]
  rfl

/-- **The reading of the test in the record coordinates intertwines with `J`**: `P_o J = J G`. -/
theorem pairReadAll_recordJ (b : Bool) :
    (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)).submatrix
        (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) *
      Y.recordJ N R' X E b =
      Y.recordJ N R' X E b * Paper.Section15Steps.gradeZeroProj Y.d [(b, false), (b, false)] := by
  ext x y
  have h := congrFun (congrFun (Y.pairReadAll_stringJ b) (cellWordEquiv Y N R' X E (Y.twoLetterWord b) x)) y
  simp only [recordJ, Matrix.mul_apply, Matrix.submatrix_apply, id] at h ⊢
  rw [← h]
  exact Fintype.sum_equiv (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) _ _ fun _ => rfl

/-- **The reading of the test in the record coordinates is `J G Jᴴ`.** -/
theorem pairReadAll_eq_recordJ (b : Bool) :
    (Matrix.of fun z y => pairReadAll Y (Y.twoLetterPartHom b) (cellPairPt S, z) (cellPairPt S, y)).submatrix
        (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) (cellWordEquiv Y N R' X E (Y.twoLetterWord b)) =
      Y.recordJ N R' X E b * Paper.Section15Steps.gradeZeroProj Y.d [(b, false), (b, false)] *
        (Y.recordJ N R' X E b)ᴴ := by
  ext x y
  have h := congrFun (congrFun (Y.pairReadAll_eq_stringJ b) (cellWordEquiv Y N R' X E (Y.twoLetterWord b) x))
    (cellWordEquiv Y N R' X E (Y.twoLetterWord b) y)
  simp only [recordJ, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply, id] at h ⊢
  exact h

end Record

end RNatCell
end SymPlGH.Evaluation.Odd.Record
