module

public import SymPlGH.Problem.Planar.PlanarThreeColouringHuntMarkedCellFibre
public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixSchedule
public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionNumeric
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Conditional
public import Mathlib.Tactic

/-!
# Source-paid 64/66-dart Hunt cell table inventory

Each lower-triangular request prints exactly one fixed plane map:
Hunt's 64-dart crossover when unmarked, and its 66-dart inequality
variant when marked. The source coordinate and mark stay on the row.
This is a block inventory, before any intercell vertex joins.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open Potts

abbrev N_numberedThreeColouringHuntCellTablesProgram := natBitEncoding
abbrev NL_numberedThreeColouringHuntCellTablesProgram := listBitEncoding N_numberedThreeColouringHuntCellTablesProgram
abbrev Rows_numberedThreeColouringHuntCellTablesProgram := prodBitEncoding NL_numberedThreeColouringHuntCellTablesProgram NL_numberedThreeColouringHuntCellTablesProgram
abbrev NumberedNumberedThreeColouringHuntCellTablesProgram.Cell := prodBitEncoding N_numberedThreeColouringHuntCellTablesProgram N_numberedThreeColouringHuntCellTablesProgram
open NumberedNumberedThreeColouringHuntCellTablesProgram
abbrev Mark_numberedThreeColouringHuntCellTablesProgram := prodBitEncoding Cell boolBitEncoding
abbrev Marks_numberedThreeColouringHuntCellTablesProgram := listBitEncoding Mark_numberedThreeColouringHuntCellTablesProgram
abbrev NumberedNumberedThreeColouringHuntCellTablesProgram.MarkRows := prodBitEncoding Mark_numberedThreeColouringHuntCellTablesProgram Rows_numberedThreeColouringHuntCellTablesProgram
abbrev NumberedNumberedThreeColouringHuntCellTablesProgram.RowList := listBitEncoding MarkRows

/-- The numeric tables of the unmarked Hunt cell. -/
def huntUnmarkedCellTables : List ℕ × List ℕ :=
  numericPottsTables huntWeakCrossoverInput

/-- The numeric tables of the marked Hunt cell. -/
def huntMarkedCellTables : List ℕ × List ℕ :=
  numericPottsTables huntMarkedCellInput

/-- The map code of a Hunt cell. -/
def huntCellCode (marked : Bool) : SymPlGH.Source.MapCode :=
  if marked then huntMarkedCellCode else huntWeakCrossoverCode

/-- The number of darts of a Hunt cell: 66 if marked, 64 otherwise. -/
def huntCellDartCount (marked : Bool) : ℕ :=
  if marked then 66 else 64

/-- A Hunt cell code has the cell dart count of its kind. -/
theorem huntCellCode_dartCount (marked : Bool) :
    (huntCellCode marked).dartCount = huntCellDartCount marked := by
  cases marked <;> rfl

/-- The numeric tables of a Hunt cell. -/
def huntCellTables (marked : Bool) : List ℕ × List ℕ :=
  if marked then huntMarkedCellTables else huntUnmarkedCellTables

/-- The requests with their cell tables. -/
def huntCellTableRows
    (requests : List ((ℕ × ℕ) × Bool)) :
    List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)) :=
  requests.map fun request => (request, huntCellTables request.2)

noncomputable def selectHuntTablesProgram :
    Program ((ℕ × ℕ) × Bool) (List ℕ × List ℕ)
      Mark_numberedThreeColouringHuntCellTablesProgram Rows_numberedThreeColouringHuntCellTablesProgram := by
  let marked := projectSecond Cell boolBitEncoding
  let yes := constant Mark_numberedThreeColouringHuntCellTablesProgram Rows_numberedThreeColouringHuntCellTablesProgram huntMarkedCellTables
  let no := constant Mark_numberedThreeColouringHuntCellTablesProgram Rows_numberedThreeColouringHuntCellTablesProgram huntUnmarkedCellTables
  exact (selectByBool Rows_numberedThreeColouringHuntCellTablesProgram).comp (marked.fanout (yes.fanout no))

noncomputable def huntCellTableRowProgram :
    Program ((ℕ × ℕ) × Bool)
      (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ))
      Mark_numberedThreeColouringHuntCellTablesProgram MarkRows :=
  (Program.identity Mark_numberedThreeColouringHuntCellTablesProgram).fanout selectHuntTablesProgram

/-- The polynomial-time program sending `requests` to `huntCellTableRows requests`. -/
noncomputable def huntCellTableRowsProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)))
      Marks_numberedThreeColouringHuntCellTablesProgram RowList :=
  mapFramedList huntCellTableRowProgram

/-- Running `huntCellTableRowsProgram` on `requests` returns `huntCellTableRows requests`. -/
@[simp] theorem huntCellTableRowsProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    huntCellTableRowsProgram.run requests =
      huntCellTableRows requests := by
  simp [huntCellTableRowsProgram, huntCellTableRows,
    huntCellTableRowProgram, selectHuntTablesProgram,
    huntCellTables]

/-- The polynomial-time program sending `graph` to `huntCellTableRows
    (graphHalfMatrixScheduleProgram.run graph)`. -/
noncomputable def graphHuntCellTableRowsProgram :
    Program NumberedThreeColouringGraph
      (List (((ℕ × ℕ) × Bool) × (List ℕ × List ℕ)))
      numberedThreeColouringBitEncoding RowList :=
  huntCellTableRowsProgram.comp graphHalfMatrixScheduleProgram

/-- Running `graphHuntCellTableRowsProgram` on `graph` returns `huntCellTableRows
    (graphHalfMatrixScheduleProgram.run graph)`. -/
@[simp] theorem graphHuntCellTableRowsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntCellTableRowsProgram.run graph =
      huntCellTableRows (graphHalfMatrixScheduleProgram.run graph) := by
  simp [graphHuntCellTableRowsProgram]

/-- The total number of darts of the cells of the requests. -/
def huntCellPrintedDarts
    (requests : List ((ℕ × ℕ) × Bool)) : ℕ :=
  (requests.map fun request => huntCellDartCount request.2).sum

end SymPlGH.Problem.NumberedThreeColouringHuntCellTablesProgram
