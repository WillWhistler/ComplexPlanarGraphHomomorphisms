module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedAction
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartStar
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartLMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCup
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHostMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The laws of the turned host action of the centre at the cell (Lemma 15.17)
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

/-- A multiplicative chart precomposed with a multiplicative inclusion is multiplicative. -/
theorem chart_mul_of_incl {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    {A B E : C} (i : A ⟶ B) (χ : B ⟶ E) (K : E ⊗ E ⟶ E) (mB : B ⊗ B ⟶ B) (mA : A ⊗ A ⟶ A) (s : ℂ)
    (hm : (χ ⊗ₘ χ) ≫ K = mB ≫ χ) (hi : (i ⊗ₘ i) ≫ mB = s • (mA ≫ i)) :
    ((i ≫ χ) ⊗ₘ (i ≫ χ)) ≫ K = (s • mA) ≫ (i ≫ χ) := by
  rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hm, ← Category.assoc, hi,
    Linear.smul_comp, Linear.smul_comp, Category.assoc]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.PosEY Notation.VIY Notation.WY Notation.padIncl_2 Notation.BraidedY
  Notation.HostY Notation.YB Notation.CBaseY Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.padιY Notation.sY
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2 Notation.EDagY
  Notation.ιP Notation.MP

/-! ### The chart of the twisted vacuum is multiplicative -/

/-- The chart of the twisted vacuum through the inclusion of the vacuum letters as one map of words. -/
theorem hostChartU_eq : hostChartU Y = (ιP) ≫ Y.jHostChartL := rfl

set_option maxHeartbeats 1600000 in
/-- The inclusion of the vacuum letters carries the unscaled product of the host, scaled by `s`, to the scaled twisted
product of the probes (`cellHostIncl_mul`). -/
theorem hostIncl_jHostMulL : ((ιP) ⊗ₘ (ιP)) ≫ Y.jHostMulL = (sY) • ((Mul₀Y) ≫ (ιP)) := by
  have hi : ((ιP) ⊗ₘ (ιP)) ≫ (MP) = (Mul₀Y) ≫ (ιP) := cellHostIncl_mul Y.M Y.xfer Y.O (corner_one Y.O.res)
    (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact (congrArg (fun F => ((ιP) ⊗ₘ (ιP)) ≫ F) (jHostMulL_eq Y)).trans
    ((Linear.comp_smul _ _ _ ((ιP) ⊗ₘ (ιP)) (sY) (MP)).trans (congrArg (fun F => (sY) • F) hi))

set_option maxHeartbeats 1600000 in
/-- **The chart of the twisted vacuum is multiplicative** (Lemma 15.16): it carries the unscaled product of the host,
scaled by the scale `s` of `W.dualEnd`, to the product of `W Wᵛ` contracting the adjacent `Wᵛ W`. -/
theorem hostChartU_mul :
    (hostChartU Y ⊗ₘ hostChartU Y) ≫ (α_ (cellW Y) (cellWv Y) (cellW Y ⊗ cellWv Y)).hom ≫
        (cellW Y ◁ (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv) ≫ (cellW Y ◁ (cellCapWvW Y ▷ cellWv Y)) ≫
        (cellW Y ◁ (λ_ (cellWv Y)).hom) = ((sY) • (Mul₀Y)) ≫ hostChartU Y := by
  exact Chains.chart_mul_of_incl (ιP) Y.jHostChartL _ Y.jHostMulL (Mul₀Y) (sY) (jHostChartL_mul Y)
    (hostIncl_jHostMulL Y)

/-- The chart on the probe letters is cut at its output by the left action of the position. -/
theorem jHostChartL_cut : Y.jHostChartL ≫ (λ_ (cellW Y ⊗ cellWv Y)).inv ≫
    (cellPosAW Y ▷ (cellW Y ⊗ cellWv Y)) ≫ (λ_ (cellW Y ⊗ cellWv Y)).hom = Y.jHostChartL := by
  have e := Y.jHostChartL_eq_comp
  have hW := (jHostChartW_cut Y).symm
  exact (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans ((congrArg (Y.probeRealW ≫ ·) hW).trans e.symm))

/-- The host chart is unchanged by the cut by the position. -/
theorem hostChartU_cut : hostChartU Y ≫ (λ_ (cellW Y ⊗ cellWv Y)).inv ≫
    (cellPosAW Y ▷ (cellW Y ⊗ cellWv Y)) ≫ (λ_ (cellW Y ⊗ cellWv Y)).hom = hostChartU Y :=
  (Category.assoc _ _ _).trans (congrArg ((ιP) ≫ ·) (jHostChartL_cut Y))

/-- **The right module law of the right leg of the chart of the twisted vacuum** (Lemmas 15.17 and 15.16):
`(r ▷ H) r = α (Wᵛ ◁ s μ₀) r` for `r = cellLegR hostChartU` and the unscaled product `μ₀` of the host. -/
theorem cellLegR_hostChartU_mul :
    (cellLegR Y (hostChartU Y) ▷ (HostY).obj) ≫ cellLegR Y (hostChartU Y) =
      (α_ (cellWv Y) (HostY).obj (HostY).obj).hom ≫
        (cellWv Y ◁ ((sY) • (Mul₀Y))) ≫ cellLegR Y (hostChartU Y) := by
  have he := Chains.legR_ract_absorb (hostChartU Y) (cellCapWvW Y) (cellPosR Y) (cellPosAW Y)
    (hostChartU_cut Y) (cellPosR Y) (cellPosR_eq_ract Y)
  exact Chains.legR_mul_of_chart (hostChartU Y) (cellCapWvW Y) (cellPosR Y) ((sY) • (Mul₀Y)) (hostChartU_mul Y) he

end RNatCell

end SymPlGH.Evaluation.Odd.Record
