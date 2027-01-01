module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPlanarizerProgram
public import SymPlGH.Problem.Planar.PlanarThreeColouringsHalfMatrixFactorBridge

/-!
# The Hunt anchor from two geometric hypotheses

The public Hunt writer is a costed program. This theorem records
the two mathematical facts that turn that particular writer
into the named planar three-colouring hardness anchor: the complete
joined grid is plane, and its official colouring count has the claimed
factor on the fused-anchor source family. Both hypotheses refer to the
literal full south/east/diagonal-turn join schedule.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCompleteAnchorBridge

open SymPlGH.Problem
open SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
open SymPlGH.Problem.PlanarThreeColouringsHalfMatrixFactorBridge
open SymPlGH.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram

theorem fusedAnchor_width_gt_one
    (formula : PositiveOneInThreeCNF) :
    1 < (fusedAnchorNumberedGraph formula).vertexCount := by
  simp only [fusedAnchorNumberedGraph_vertexCount]
  omega

/-- On the fused-anchor family the public costed program returns the
literal complete Hunt join, with no small-width default. -/
theorem graphHuntPlanarizerProgram_fusedAnchor_run
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (formula : PositiveOneInThreeCNF) :
    (graphHuntPlanarizerProgram hplane).run
        (fusedAnchorNumberedGraph formula) =
      ⟨(graphHuntFullJoinedMap
          (fusedAnchorNumberedGraph formula)).val,
        hplane _ (fusedAnchor_width_gt_one formula)⟩ := by
  rw [graphHuntPlanarizerProgram_run]
  simp only [graphHuntPlanarizerOutput,
    dite_eq_left (fusedAnchor_width_gt_one formula)]

end SymPlGH.Problem.NumberedThreeColouringHuntCompleteAnchorBridge
