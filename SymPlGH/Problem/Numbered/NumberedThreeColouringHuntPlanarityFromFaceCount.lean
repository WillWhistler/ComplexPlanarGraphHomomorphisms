module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntPhysicalEulerCount
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntForestComponentCount
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntFullPacketBridge
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntFullJoinConnectivity
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntJoinedNonempty
public import SymPlGH.Source.Map.MapFiniteCornerJoinEulerCounts

/-!
# The precise remaining face-count interface for Hunt planarity

The physical grid's connectivity, vertex separation, initial
component count and packet Euler arithmetic are proved. This
theorem isolates the one remaining geometric inequality: enough
face cycles in the final 64/66-dart rotation table.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntPortPacket

/-- The concrete Hunt grid is plane if its face count meets the
explicit lower bound predicted by the compact square, triangle and
exterior face indices. -/
theorem graphHuntFullJoinedMap_isPlane_of_faceLowerBound
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount)
    (hfaces :
      (graphHuntSignalInitialMap graph).val.faceCount +
        Fintype.card (FaceIndex graph.vertexCount) ≤
      (graphHuntFullJoinedMap graph).val.faceCount +
        (halfMatrixCells graph.vertexCount).length) :
    (graphHuntFullJoinedMap graph).val.IsPlane := by
  exact (graphHuntSignalInitialMap graph).joinFold_isPlane_of_faceLowerBound
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph))
    (graphHuntSignalInitialMap_componentCount_eq_cells graph)
    (graphHuntFullTypedSites graph)
    (graph_hunt_full_distinct_vertex_join_schedule graph)
    (graphHuntFullJoinedMap_connected_of_distinctVertices
      graph hwidth (graph_hunt_full_distinct_vertex_join_schedule graph))
    (graphHuntFullJoinedMap_nonempty graph hwidth)
    hfaces
    (graphHuntFullTypedSites_length_plus_two_eq_cells_add_faces
      graph hwidth)

end SymPlGH.Problem
