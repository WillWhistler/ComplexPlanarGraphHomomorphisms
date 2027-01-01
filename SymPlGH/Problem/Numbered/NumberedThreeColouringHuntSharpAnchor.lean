module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPhysicalFaceLowerBound
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPlanarityFromFaceCount
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCompleteAnchorBridge
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntBoundarySourceEquiv
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPlanarizerProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntFullJoinConnectivity
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntJoinedNonempty
/-!
# Completed planar three-colouring counting anchor

The literal source-paid Hunt grid has enough physical face cycles.
Its exact Euler count and connectivity make it a plane rotation map.
The checked fixed-carrier colour count and costed public compiler
then prove the named sharp-#P-complete starting problem.
-/

@[expose] public section

namespace SymPlGH.Problem

open NumberedThreeColouringHuntCellTablesProgram

/-- Every nontrivial literal Hunt grid is a connected plane map. -/
theorem graphHuntFullJoinedMap_isPlane
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    (graphHuntFullJoinedMap graph).val.IsPlane :=
  graphHuntFullJoinedMap_isPlane_of_faceLowerBound graph hwidth
    (graphHuntFull_faceLowerBound graph (by omega))

end SymPlGH.Problem
