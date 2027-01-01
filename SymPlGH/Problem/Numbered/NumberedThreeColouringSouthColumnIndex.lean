module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixGlueSchedule
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListComponents
public import Mathlib.Tactic
public import SymPlGH.Source.Map.MapFiniteCornerJoinPredicateInvariant
public import SymPlGH.Problem.Numbered.NumberedThreeColouringPhysicalSignalJoinFoldProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringCrossingBoundaryEmbedding
public import SymPlGH.Source.Permutation.PermutationMarkedSegmentSwap
public import SymPlGH.Source.Map.MapFiniteCornerJoinFreshTarget
public import SymPlGH.Source.Map.MapFiniteCornerJoinBoundarySemiconjugacy
public import SymPlGH.Source.Permutation.PermutationFreshSwapFold
/-!
# Unique physical block index of a lower-triangular cell

The public half-matrix schedule contains each valid `(row,column)`
exactly once, independently of its edge mark. This index identifies
the 740-dart guarded crossing used by the south and east packets.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

open NumberedThreeColouringHalfMatrixSchedule

/-- The schedule coordinates are the lower-triangular cells in order. -/
theorem graphRequests_coordinates
    (graph : NumberedThreeColouringGraph) :
    (graphHalfMatrixScheduleProgram.run graph).map Prod.fst =
      halfMatrixCells graph.vertexCount := by
  simp [graphHalfMatrixScheduleProgram_run, halfMatrixSchedule,
    List.map_map, Function.comp_def]

end SymPlGH.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
