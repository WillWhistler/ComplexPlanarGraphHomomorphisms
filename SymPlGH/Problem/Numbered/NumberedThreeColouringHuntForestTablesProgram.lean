module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHuntCellOffsetsProgram
public import SymPlGH.Problem.Planar.PlanarPottsDisjointSumListProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Exact numeric table of the disjoint Hunt cell forest

The source-paid inventory is folded into one numbered rotation and
pairing table. Its exact value is the typed disjoint-sum `MapCode`.
This stage still performs no intercell joins.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Problem.Potts
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

abbrev N_numberedThreeColouringHuntForestTablesProgram := natBitEncoding
abbrev NL_numberedThreeColouringHuntForestTablesProgram := listBitEncoding N_numberedThreeColouringHuntForestTablesProgram
abbrev Rows_numberedThreeColouringHuntForestTablesProgram := prodBitEncoding NL_numberedThreeColouringHuntForestTablesProgram NL_numberedThreeColouringHuntForestTablesProgram
abbrev NumberedThreeColouringHuntForestTablesProgram.Cell := prodBitEncoding N_numberedThreeColouringHuntForestTablesProgram N_numberedThreeColouringHuntForestTablesProgram
open NumberedThreeColouringHuntForestTablesProgram
abbrev Mark_numberedThreeColouringHuntForestTablesProgram := prodBitEncoding Cell boolBitEncoding
abbrev Marks_numberedThreeColouringHuntForestTablesProgram := listBitEncoding Mark_numberedThreeColouringHuntForestTablesProgram
abbrev NumberedThreeColouringHuntForestTablesProgram.MarkRows := prodBitEncoding Mark_numberedThreeColouringHuntForestTablesProgram Rows_numberedThreeColouringHuntForestTablesProgram
abbrev NumberedThreeColouringHuntForestTablesProgram.RowList := listBitEncoding MarkRows
abbrev NumberedThreeColouringHuntForestTablesProgram.RowsList := listBitEncoding Rows_numberedThreeColouringHuntForestTablesProgram

/-- The tables of the Hunt cell table rows are the Potts tables of the Hunt cell block codes. -/
theorem huntCellTableRows_map_tables
    (requests : List ((ℕ × ℕ) × Bool)) :
    (huntCellTableRows requests).map Prod.snd =
      (huntCellBlockCodes requests).map rawPottsTables := by
  simp only [huntCellTableRows, huntCellBlockCodes,
    List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro request _
  cases request.2 <;> rfl

noncomputable def huntCellRowsOnlyProgram :
    Program (List (((ℕ × ℕ) × Bool) ×
      (List ℕ × List ℕ))) (List (List ℕ × List ℕ))
      RowList RowsList :=
  mapFramedList (projectSecond Mark_numberedThreeColouringHuntForestTablesProgram Rows_numberedThreeColouringHuntForestTablesProgram)

/-- The polynomial-time program sending `requests` to `rawPottsTables (huntCellForestCode
    requests)`. -/
noncomputable def huntCellForestTablesProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List ℕ × List ℕ) Marks_numberedThreeColouringHuntForestTablesProgram Rows_numberedThreeColouringHuntForestTablesProgram := by
  let rows : Program _ _ Marks_numberedThreeColouringHuntForestTablesProgram RowsList :=
    huntCellRowsOnlyProgram.comp huntCellTableRowsProgram
  let initial : Program _ _ Marks_numberedThreeColouringHuntForestTablesProgram Rows_numberedThreeColouringHuntForestTablesProgram :=
    constant Marks_numberedThreeColouringHuntForestTablesProgram Rows_numberedThreeColouringHuntForestTablesProgram ([], [])
  exact disjointSumListCappedTablesProgram.comp
    (initial.fanout rows)

/-- The printed rows are literally the rotation and pairing tables
of the separate 64/66-dart map blocks in schedule order. -/
theorem huntCellForestTablesProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellForestTablesProgram.run requests =
      rawPottsTables (huntCellForestCode requests) := by
  have hrows := huntCellTableRows_map_tables requests
  change disjointSumListCappedTablesProgram.run
      (([], []), (huntCellTableRows requests).map Prod.snd) =
        rawPottsTables
          (disjointSumList huntCellEmptyCode
            (huntCellBlockCodes requests))
  rw [hrows]
  exact disjointSumListCappedTablesProgram_correct
    huntCellEmptyCode (huntCellBlockCodes requests)

/-- The polynomial-time program sending `graph` to `rawPottsTables (huntCellForestCode
    (graphHalfMatrixScheduleProgram.run graph))`. -/
noncomputable def graphHuntCellForestTablesProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ)
      numberedThreeColouringBitEncoding Rows_numberedThreeColouringHuntForestTablesProgram :=
  huntCellForestTablesProgram.comp graphHalfMatrixScheduleProgram

/-- The forest tables program returns the Potts tables of the Hunt cell forest code of the graph's
    half-matrix schedule. -/
@[simp] theorem graphHuntCellForestTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellForestTablesProgram.run graph =
      rawPottsTables
        (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)) := by
  rw [graphHuntCellForestTablesProgram,
    Program.comp_run, huntCellForestTablesProgram_run]

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
