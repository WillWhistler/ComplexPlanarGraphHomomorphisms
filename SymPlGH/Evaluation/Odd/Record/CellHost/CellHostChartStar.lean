module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostJIdent
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartW
public import SymPlGH.Decision.Spaces.Pair.ChartSubalgebraStar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the twisted vacuum of the cell into the wire algebra is multiplicative (Lemma 15.16,
# Lemma 15.17)

Lemma 15.16 (the vacuum `C_0 = A_0 ⊗_τ D_0` of the host `C = P_t ⊗_τ P_f`), Section 15
(`C := S Sᵛ`, the pad included into `W Wᵛ`), Lemma 15.17.

At the cell of the last pair of slots, with `ι` the inclusion of the two vacuum letters into the probes, `χ` the chart
of the host letters on the pad and `ι_pad` the inclusion of the pad `S Sᵛ` into `W Wᵛ`:

* `RNatCell.cellVacChart`: **the chart of the twisted vacuum into the wire algebra**, `ι ≫ χ ≫ ι_pad`;
* `RNatCell.cellVacChart_mul`: it carries the twisted product of the host compressed to the vacuum letters,
  `(ι ⊗ ι) m_C`, to the product of `W.dualEnd s` (`s` the scale of the pad algebra);
* `RNatCell.cellVacChart_hostMul`: **the product of the twisted vacuum read through the chart is `k_t k_f` times the
  product of `W.dualEnd s`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.CrossEY Notation.MuCY Notation.VIY Notation.WY Notation.padIncl_2 Notation.padιY
  Notation.sY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Mul₀Y_2

/-- **The chart of the twisted vacuum of the cell into the wire algebra** `W Wᵛ`: the inclusion of the two vacuum
letters into the probes, the chart of the host letters on the pad and the inclusion of the pad. -/
abbrev cellVacChart := (VIY).hom ≫ Y.jHostChart ≫ (padIncl)

/-- **The chart of the twisted vacuum is multiplicative** (Section 15): it carries the twisted product of
the host on the vacuum letters to the product of `W.dualEnd s`. -/
theorem cellVacChart_mul :
    (Y.cellVacChart ⊗ₘ Y.cellVacChart) ≫ (BimCat.dualEnd (WY) (sY)).mul =
      ((VIY).hom ⊗ₘ (VIY).hom) ≫ (MuCY).hom ≫ Y.jHostChart ≫ (padIncl) := by
  have hp0 := BimCat.pairIncl_mul (padιY)
    (BimCat.cutι_iso (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
      (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
      (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
      (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))) (sY)
  have hm := Y.jHostChart_mul
  have e : (Y.cellVacChart ⊗ₘ Y.cellVacChart) =
      ((VIY).hom ⊗ₘ (VIY).hom) ≫ (Y.jHostChart ⊗ₘ Y.jHostChart) ≫
        (((padιY) ⊗ₘ BimCat.conjHom (padιY)) ⊗ₘ ((padιY) ⊗ₘ BimCat.conjHom (padιY))) := by
    simp only [cellVacChart, BimCat.cutPairIncl, MonoidalCategory.tensorHom_comp_tensorHom]
  have s1 := congrArg (fun t => ((VIY).hom ⊗ₘ (VIY).hom) ≫ (Y.jHostChart ⊗ₘ Y.jHostChart) ≫ t) hp0
  have s2 := congrArg (fun t => ((VIY).hom ⊗ₘ (VIY).hom) ≫ t ≫ (padIncl)) hm
  refine (congrArg (fun t => t ≫ (BimCat.dualEnd (WY) (sY)).mul) e).trans ?_
  have a2 := congrArg (fun t => ((VIY).hom ⊗ₘ (VIY).hom) ≫ t) (Category.assoc (Y.jHostChart ⊗ₘ Y.jHostChart)
    (BimCat.cutEnd (Y.M.cellPos Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
        (Y.M.cellPos_central Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (WY)
        (Y.M.cellPos_mul_self Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR))
        (Y.M.cellPos_star Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)) (sY)).mul (padIncl))
  have a3 := congrArg (fun t => ((VIY).hom ⊗ₘ (VIY).hom) ≫ t) (Category.assoc (MuCY).hom Y.jHostChart (padIncl))
  exact (Category.assoc _ _ _).trans ((congrArg (fun t => ((VIY).hom ⊗ₘ (VIY).hom) ≫ t)
    (Category.assoc _ _ _)).trans (s1.trans (a2.symm.trans (s2.trans a3))))

/-- **The unscaled product of the twisted vacuum read through the chart is the product of `W.dualEnd s`**
(Lemma 15.16): the product of the host compressed to the vacuum keeps the vacuum. -/
theorem cellVacChart_mul₀ :
    (Y.cellVacChart ⊗ₘ Y.cellVacChart) ≫ (BimCat.dualEnd (WY) (sY)).mul = (Mul₀Y).hom.hom ≫ Y.cellVacChart := by
  have h0 := cellHostMul₀_hom Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem
    Y.gradeVe_pos
  have hc := cellHostMul_closed Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hm := Y.cellVacChart_mul
  have hcW := (Category.assoc _ _ _).trans ((congrArg (fun t => ((VIY) ⊗ₘ (VIY)) ≫ t) (Category.assoc _ _ _)).trans hc)
  have T := (congrArg (fun t => t ≫ (VIY)) h0).trans hcW
  have T1 := congrArg InducedCategory.Hom.hom T
  have T2 := congrArg (fun t => t ≫ Y.jHostChart ≫ (padIncl)) T1
  exact hm.trans ((Category.assoc _ _ _).symm.trans (T2.symm.trans (Category.assoc _ _ _)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
