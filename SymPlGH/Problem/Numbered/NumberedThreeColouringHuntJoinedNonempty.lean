module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntFullJoinFoldProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringSouthColumnIndex
public import Mathlib.Tactic

/-!
# A nonempty Hunt grid has a nonempty joined dart carrier

The lower-triangular schedule contains cell `(1,0)` at every width
greater than one. Each such cell carries at least 64 darts, and
corner joins keep the original dart carrier exactly.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringPhysicalSignalJoinFoldProgram

/-- A graph with at least two vertices has a nonempty half-matrix schedule. -/
theorem graphHuntCells_nonempty
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    (graphHalfMatrixScheduleProgram.run graph).length > 0 := by
  have hcell : (1, 0) ∈ halfMatrixCells graph.vertexCount :=
    (halfMatrixCells_mem_iff graph.vertexCount 1 0).mpr
      ⟨by omega, by omega⟩
  have hkey : (1, 0) ∈
      (graphHalfMatrixScheduleProgram.run graph).map Prod.fst := by
    rw [graphRequests_coordinates]
    exact hcell
  obtain ⟨entry, hentry, _⟩ := List.mem_map.mp hkey
  exact List.length_pos_of_mem hentry

/-- The full joined hunt map is nonempty. -/
theorem graphHuntFullJoinedMap_nonempty
    (graph : NumberedThreeColouringGraph)
    (hwidth : 1 < graph.vertexCount) :
    0 < (graphHuntFullJoinedMap graph).val.dartCount := by
  have hcount := (graphHuntFullJoinedMap graph).property
  rw [hcount, huntCellForestCode_dartCount,
    huntCellPrintedDarts_formula]
  have hlength := graphHuntCells_nonempty graph hwidth
  omega

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
