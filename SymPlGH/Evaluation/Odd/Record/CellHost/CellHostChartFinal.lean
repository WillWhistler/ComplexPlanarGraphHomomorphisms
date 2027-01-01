module

public import SymPlGH.Evaluation.Odd.Record.ChartFinalProjection
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the host letters is onto the pad (Lemma 15.17 `P P^* = 1_F`, Section 15)

Lemma 15.17.

* `RNatCell.splits_adj_comp`: the range projection of the two splittings of the corners is the action of the position
  of the cell;
* `RNatCell.jHostChart_adj_comp`: **the chart of the host letters is coisometric onto the double cut `S Sᵛ`**:
  `χ_H^* χ_H = 1` (with `jHostChart_comp_adj`, a partial isometry from the position onto the pad).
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

open scoped Notation.JCY Notation.SplRY_SplLY Notation.posY Notation.chiY


/-- **The range projection of the two splittings of the corners is the action of the position of the cell.** -/
theorem splits_adj_comp :
    BimCat.adj ((SplRY).j ⊗ₘ (SplLY).j) ≫ ((SplRY).j ⊗ₘ (SplLY).j) = unitLeft (posY) _ := by
  have hR := Y.M.cellSplitCalARight_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hL := Y.M.cellSplitCalALeft_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (Y.lastSlotL, Y.lastSlotR) Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  have hc := Y.M.posCommutes_calA_right Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (Y.lastSlotL, Y.lastSlotR)
  have hq := Y.M.leftPosS_comp_rightPosS Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR)
  rw [hq] at hR hL hc
  exact (congrArg (fun t => t ≫ ((SplRY).j ⊗ₘ (SplLY).j)) (BimCat.adj_tensorHom_bim _ _)).trans
    ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (fun a b => a ⊗ₘ b) hR hL).trans
      (unitLeft_tensorHom_of_commutes (posY_idem Y) hc)))

/-- **The chart of the host letters is coisometric onto the double cut** (Lemma 15.17 `P P^* = 1_F`, Lemma 15.16). -/
theorem jHostChart_adj_comp : BimCat.adj Y.jHostChart ≫ Y.jHostChart = 𝟙 _ := by
  have hi : ((JCY).iB ⊗ₘ (JCY).iA) ≫ BimCat.adj ((JCY).iB ⊗ₘ (JCY).iA) = 𝟙 _ := by
    have h1 := (JCY).iB_iso
    have h2 := (JCY).iA_iso
    exact (congrArg (fun t => ((JCY).iB ⊗ₘ (JCY).iA) ≫ t) (BimCat.adj_tensorHom_bim _ _)).trans
      ((MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
        ((congrArg₂ (fun a b => a ⊗ₘ b) h1 h2).trans (MonoidalCategory.id_tensorHom_id _ _)))
  have hcc := Y.M.cellPadChart_range Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hpc := Y.M.cellPadChart_fixed Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.DR) (cpass_whole Y.O.res Y.M.AL)
    (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.AR)
    (cpass_whole Y.O.res Y.M.L1) (Y.lastSlotL, Y.lastSlotR) (cpass_whole Y.O.res Y.M.Lv)
  have hpb : unitLeft (posY) _ ≫ BimCat.adj ((SplRY).j ⊗ₘ (SplLY).j) ≫ ((SplRY).j ⊗ₘ (SplLY).j) =
      unitLeft (posY) _ := by
    rw [splits_adj_comp Y]
    exact unitLeft_idem' (posY_idem Y) _
  exact bim_chart_adj_comp _ _ _ (posY) hi hcc hpc
    (Y.M.cellPos_unitLeft_adj Y.O (corner_one Y.O.res) (Y.lastSlotL, Y.lastSlotR) _) hpb

end RNatCell

end SymPlGH.Evaluation.Odd.Record
