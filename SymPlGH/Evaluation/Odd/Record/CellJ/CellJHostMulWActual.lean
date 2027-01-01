module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartLeftAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The product of the host on the wire twin of the two probes is actual (Lemmas 15.17 and 15.16)

Lemmas 15.17 and 15.16.

* `jHostMulW_hom`: the product `jHostMulW` as a map of words: the adjoints of the realizations of the probes, the
  twisted product of the host scaled by `c_S`, and the realizations;
* `jHostMulW_actual`: **it is actual**, the premise `hμ` of the module law of the right leg at the copied pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.EDagY Notation.CrossEY Notation.MuCY Notation.UReal Notation.WLY Notation.cSY
  SymPlGH.Evaluation.Odd.Record.Notation.padInclY

/-- **The product of the wire twin is the product of the host read through the realizations of the probes**, as a
map of the words: the adjoints of the realizations of the two probes, the twisted product of the host scaled by `c_S`,
and the realizations. -/
theorem jHostMulW_hom : Y.jHostMulW.hom =
    (((EDagY).adjoint ((UReal) true).toReal.incl ⊗ₘ (EDagY).adjoint ((UReal) false).toReal.incl) ⊗ₘ
      ((EDagY).adjoint ((UReal) true).toReal.incl ⊗ₘ (EDagY).adjoint ((UReal) false).toReal.incl)) ≫
      ((cSY) • (MuCY)) ≫ (((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl) :=
  InducedCategory.hom_ext rfl

set_option maxHeartbeats 300000 in
/-- **The product of the wire twin is actual** (the premise `hμ` of `jHostChartW_supportLeg_mul`): the realizations of
the probes and their adjoints, the host product and the scale `c_S`, a value of a nonzero element of the field. -/
theorem jHostMulW_actual : Y.jHostMulW.hom ∈ (EActY).actual := by
  have hI : (((UReal) true).toReal.incl ⊗ₘ ((UReal) false).toReal.incl) ∈ (EActY).actual :=
    tensor_actual ((UReal) true).toReal.incl_actual ((UReal) false).toReal.incl_actual
  have hA : ((EDagY).adjoint ((UReal) true).toReal.incl ⊗ₘ (EDagY).adjoint ((UReal) false).toReal.incl) ∈
      (EActY).actual :=
    tensor_actual ((EActY).adjoint_mem ((UReal) true).toReal.incl_actual)
      ((EActY).adjoint_mem ((UReal) false).toReal.incl_actual)
  have hc : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = (cSY) := by
    obtain ⟨t, ht, he⟩ := chartScale_inv_field Y
    exact ⟨t⁻¹, inv_ne_zero ht, by rw [map_inv₀, he, inv_inv]⟩
  have hm := cellJHostMul_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have h := (EActY).comp_mem (tensor_actual hA hA) ((EActY).comp_mem (Y.smul_actual_of_field hc hm) hI)
  rw [jHostMulW_hom Y]
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
