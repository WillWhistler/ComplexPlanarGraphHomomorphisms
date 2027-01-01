module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeSelfAbsorb
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeFamily
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeWord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The product of each probe code absorbs the self-crossing of its lift, at the cell (Lemma 15.17)

See Section 15.

At the cell of a support pair (`RNatCell`), for each probe `k` with its total-zero lift `R_k` among the code lifts,
the inclusion `j_k : R_k → P_k ⊗ P_k`, the code projection `e_k = j_k E_k j_k^*` and the product of the code
`m_k = (j_k ⊗ j_k) μ_k j_k^*` (`cellGradeE`, `cellGradeMul`): **`(e_k ⊗ e_k) c_(R_k, R_k) m_k = (e_k ⊗ e_k) m_k`**
(`RNatCell.codeLift_selfAbsorb`), from `cellCodeSelfAbsorb_false` and `cellCodeSelfAbsorb_true` at the corner of the
cell.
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.EDagY Notation.GEY_2 Notation.GMulY

set_option hygiene false in
local notation "jY" k:max => ((Y.codeLifts (.inr k)).incl ≫
  (((ExtCY).side k).probe.obj ◁ (ρ_ ((ExtCY).side k).probe.obj).hom))

/-- **The product of each probe code absorbs the self-crossing of its total-zero lift on the code range** (Lemma 15.17):
`(e_k ⊗ e_k) c_(R_k, R_k) m_k = (e_k ⊗ e_k) m_k`, with `e_k = j_k E_k j_k^*` and `m_k = (j_k ⊗ j_k) μ_k j_k^*` for the
inclusion `j_k` of the total-zero lift into the square of the probe. -/
theorem codeLift_selfAbsorb (k : Bool) :
    (((jY k) ≫ (GEY) k ≫ (EDagY).adjoint (jY k)) ⊗ₘ ((jY k) ≫ (GEY) k ≫ (EDagY).adjoint (jY k))) ≫
        Detectors.Alpha.liftCross (D := ExtCY) (S := (ExtCY).side) (side := Sum.elim id id)
          (fun k => ((UReal) k).toReal) Y.codeLifts (.inr k) (.inr k) ≫
        ((jY k) ⊗ₘ (jY k)) ≫ (GMulY) k ≫ (EDagY).adjoint (jY k) =
      (((jY k) ≫ (GEY) k ≫ (EDagY).adjoint (jY k)) ⊗ₘ ((jY k) ≫ (GEY) k ≫ (EDagY).adjoint (jY k))) ≫
        ((jY k) ⊗ₘ (jY k)) ≫ (GMulY) k ≫ (EDagY).adjoint (jY k) := by
  cases k
  · exact cellCodeSelfAbsorb_false Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  · exact cellCodeSelfAbsorb_true Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

end RNatCell

end SymPlGH.Evaluation.Odd.Record
