module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntSignalJoinFoldProgram
public import SymPlGH.Source.Map.MapDisjointSumComponents

/-!
# Components of the physical Hunt cell forest

The empty starter has no components and each 64/66-dart Hunt cell
has one. The numbered disjoint-sum fold therefore has exactly one
component per checked lower-triangular cell.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts

open SymPlGH.Source

/-- Component counts add across the literal disjoint-sum list. -/
theorem disjointSumList_componentCount
    (head : MapCode) (tail : List MapCode)
    (hhead : head.WellFormed)
    (htail : ∀ code ∈ tail, code.WellFormed) :
    (disjointSumList head tail).componentCount =
      head.componentCount +
        (tail.map MapCode.componentCount).sum := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simp
  | cons next rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (head.disjointSum next)
        (head.disjointSum_wellFormed next hhead (htail next (by simp)))]
      · rw [head.disjointSum_componentCount next hhead
          (htail next (by simp))]
        omega
      · intro code hmem
        exact htail code (by simp [hmem])

end SymPlGH.Problem.Potts

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Source

set_option maxRecDepth 8192

/-- The Hunt cell forest has one component per request. -/
theorem huntCellForestCode_componentCount
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellForestCode requests).componentCount = requests.length := by
  rw [huntCellForestCode, disjointSumList_componentCount]
  · simp only [huntCellBlockCodes,
      List.map_map, Function.comp_def]
    have hcell (request : (ℕ × ℕ) × Bool) :
        (huntCellCode request.2).componentCount = 1 := by
      cases request.2
      · exact huntWeakCrossoverCode.componentCount_eq_one_of_connected
          huntWeakCrossoverCode_isPlane.2.2.1
          huntWeakCrossoverCode_isPlane.2.1
      · exact huntMarkedCellCode.componentCount_eq_one_of_connected
          huntMarkedCellCode_isPlane.2.2.1
          huntMarkedCellCode_isPlane.2.1
    have hempty : huntCellEmptyCode.componentCount = 0 := by decide
    rw [hempty]
    simp_rw [hcell]
    simp
  · exact huntCellEmptyCode_isPlanar.1
  · intro code hcode
    obtain ⟨request, _, rfl⟩ := List.mem_map.mp hcode
    exact (huntCellCode_isPlanar request.2).1

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

namespace SymPlGH.Problem

open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntCellTablesProgram

/-- The actual fixed-carrier Hunt forest starts with one connected
component per lower-triangular cell of the public source graph. -/
theorem graphHuntSignalInitialMap_componentCount_eq_cells
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalInitialMap graph).val.componentCount =
      (halfMatrixCells graph.vertexCount).length := by
  change (huntCellForestCode
    (graphHalfMatrixScheduleProgram.run graph)).componentCount = _
  rw [huntCellForestCode_componentCount,
    graphHalfMatrixScheduleProgram_run]
  simp [halfMatrixSchedule]

end SymPlGH.Problem
