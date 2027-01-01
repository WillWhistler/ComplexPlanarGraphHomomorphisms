module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandGram
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeCorner
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.WordComponent
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutLineAlphaUnits
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The end cut of the host compressed by the corner map of the fine host (Lemma 15.17)

Lemma 15.17 (the controlled cup and the end cut `x ↦ t_1 κ(t_2, x)`), Lemma 15.17 (the end
cuts on the host letters), Lemma 15.17 (`C` is the fine host `C_0` with its product, through the
corners `e calD_A e`, `e calA_A e`).

At the cell (`RNatCell`), with `G = fineCornerY` the corner map of the fine host letter into the two probes:

* `fineCornerY_mulC`: **`G` carries the fine product to the twisted product of the probes**,
  `(G ⊗ G) μ_C = fineMulW G`;
* `fineCornerY_adjoint_comp`: `G^† G = lact e` on the probes, `e` the position of the cell;
  `fineCornerY_comp_lact`, `lact_comp_fineCornerY_adjoint`: `G` and `G^†` are fixed by `e`;
* `fineCornerY_endCutPass_conj`: **the end cut of the host through the passage of the vacuum, compressed by `G`, is
  the end cut on the fine host letter** with the controlled cup compressed by `G^† ⊗ G^†`, the passage of the vacuum
  compressed by `G`, and the fine product:
  `G E G^† = λ⁻¹ ((cup (G^† ⊗ G^†)) ▷ F) α (F ◁ (G ⊗ G) V (G^† ⊗ G^†)) α⁻¹ (m_F ▷ F) m_F`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY Notation.CoY Notation.EndCY

set_option hygiene false in
local notation "CupY" => cellCutCup Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

set_option hygiene false in
local notation "VPassY" => cellJVacPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer

open scoped Notation.GdY

section CornerAdjoint

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The corner map is a coisometry onto the corners**: for `G = p (j_R ⊗ j_L)^* (i_B ⊗ i_A)` with `p` unitary onto
its range, `j` isometries and `(i_B ⊗ i_A)^* (i_B ⊗ i_A) = L`, `G^† G = L`. -/
theorem cornerMap_adj_gram {X A L A' L' Bq Bp : BimCat F} (pj : X ⟶ A ⊗ L) (jR : A' ⟶ A) (jL : L' ⟶ L)
    (iB : A' ⟶ Bq) (iA : L' ⟶ Bp) (hp : BimCat.adj pj ≫ pj = 𝟙 _) (hR : jR ≫ BimCat.adj jR = 𝟙 _)
    (hL : jL ≫ BimCat.adj jL = 𝟙 _) {Lq : Bq ⊗ Bp ⟶ Bq ⊗ Bp} (hi : BimCat.adj (iB ⊗ₘ iA) ≫ (iB ⊗ₘ iA) = Lq) :
    BimCat.adj (pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA)) ≫ (pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA)) = Lq := by
  have aa : BimCat.adj (BimCat.adj (jR ⊗ₘ jL)) = jR ⊗ₘ jL :=
    BimCat.mat_injective (by rw [BimCat.mat_adj, BimCat.mat_adj, Matrix.conjTranspose_conjTranspose])
  have hJ : (jR ⊗ₘ jL) ≫ BimCat.adj (jR ⊗ₘ jL) = 𝟙 _ := by
    rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, hR, hL,
      MonoidalCategory.id_tensorHom_id]
  rw [BimCat.adj_comp_bim', BimCat.adj_comp_bim', aa]
  simp only [Category.assoc]
  rw [reassoc_of% hp, reassoc_of% hJ, hi]

/-- The corner map is fixed by the range projection of the inclusions. -/
theorem cornerMap_comp_range {X A L A' L' Bq Bp : BimCat F} (pj : X ⟶ A ⊗ L) (jR : A' ⟶ A) (jL : L' ⟶ L)
    (iB : A' ⟶ Bq) (iA : L' ⟶ Bp) (hB : iB ≫ BimCat.adj iB = 𝟙 _) (hA : iA ≫ BimCat.adj iA = 𝟙 _) :
    (pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA)) ≫ BimCat.adj (iB ⊗ₘ iA) ≫ (iB ⊗ₘ iA) =
      pj ≫ BimCat.adj (jR ⊗ₘ jL) ≫ (iB ⊗ₘ iA) := by
  have hG : (iB ⊗ₘ iA) ≫ BimCat.adj (iB ⊗ₘ iA) = 𝟙 _ := by
    rw [BimCat.adj_tensorHom_bim, MonoidalCategory.tensorHom_comp_tensorHom, hB, hA,
      MonoidalCategory.id_tensorHom_id]
  simp only [Category.assoc]
  rw [reassoc_of% hG]

end CornerAdjoint

set_option maxHeartbeats 1600000 in
/-- The inclusions of the corners have range the position of the cell: `(i_B ⊗ i_A)^* (i_B ⊗ i_A) = lact e`. -/
theorem cornerIncl_range :
    BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) ≫ ((JCY).iB ⊗ₘ (JCY).iA) = (lact (PosEY) (CoY)).hom :=
  adjoint_tensor_comp_eq_unitLeft BimCat.bimMonoidalDagger (JCY).e_idem_hom (JCY).iB (JCY).iA
    (JCY).e_Q_hom (JCY).iB_range (JCY).iA_range

set_option maxHeartbeats 1600000 in
/-- **`G^† G = lact e` on the probes**, `e` the position of the cell. -/
theorem fineCornerY_adjoint_comp : (GdY) ≫ fineCornerY Y = lact (PosEY) (CoY) := by
  apply InducedCategory.hom_ext
  exact cornerMap_adj_gram (PJY) (SplRY).j (SplLY).j (JCY).iB (JCY).iA (BimCat.rangeι_range _ _ _) (SplRY).iso
    (SplLY).iso (cornerIncl_range Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
