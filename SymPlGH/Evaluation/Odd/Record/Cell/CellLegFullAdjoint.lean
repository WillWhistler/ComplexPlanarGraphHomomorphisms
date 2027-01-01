module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedStarMap
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The adjoint of the uncut right leg at the cell (Lemma 15.17)

Lemma 15.17 (the right legs act on `Wᵛ`, with the adjoint law of the chart).

The adjoint of the full right leg on the wire twin is the leg composed with the cup of the chart (`legFull_adjoint`,
from `legU_adjoint` with `jHostChartW_cup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.EDagY Notation.AWY


/-- The uncut right leg of the host chart is the chart beside `Wᵛ`, the associator, the adjoint cup
    beside `Wᵛ` and the left unitor. -/
theorem cellLegR_fullHost : cellLegR Y (Y.jHostChartW) = (cellWv Y ◁ Y.jHostChartW) ≫
    (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ ((AWY).adjoint (cellCupW Y) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom :=
  Chains.leg_comp_of_fix (Y.jHostChartW) ((AWY).adjoint (cellCupW Y)) (cellPosR Y) (jHostChartW_posR Y)

set_option maxHeartbeats 1600000 in
/-- The adjoint of the uncut right leg. -/
theorem legFull_adjoint : (AWY).adjoint (cellLegR Y (Y.jHostChartW)) = (ρ_ (cellWv Y)).inv ≫
    (cellWv Y ◁ Y.cellJCupW) ≫ (α_ (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (cellLegR Y (Y.jHostChartW) ▷ (Y.jRealWord ⊗ Y.jRealWord)) := by
  have hsn : (ρ_ (cellWv Y)).inv ≫ (cellWv Y ◁ (AWY).adjoint (cellCapW Y)) ≫
      (α_ (cellWv Y) (cellW Y) (cellWv Y)).inv ≫ ((AWY).adjoint (cellCupW Y) ▷ cellWv Y) ≫ (λ_ (cellWv Y)).hom =
        𝟙 (cellWv Y) := cellWv_snake Y
  have h := Chains.legR_adjoint_of_cup (AWY) (Y.jHostChartW) ((AWY).adjoint (cellCapW Y)) (cellCupW Y) Y.cellJCupW hsn
    (jHostChartW_cup Y)
  have e := cellLegR_fullHost Y
  exact (congrArg (AWY).adjoint e).trans (h.trans (congrArg (fun l => (ρ_ (cellWv Y)).inv ≫
    (cellWv Y ◁ Y.cellJCupW) ≫ (α_ (cellWv Y) (Y.jRealWord ⊗ Y.jRealWord) (Y.jRealWord ⊗ Y.jRealWord)).inv ≫
      (l ▷ (Y.jRealWord ⊗ Y.jRealWord))) e.symm))
end RNatCell
end SymPlGH.Evaluation.Odd.Record
