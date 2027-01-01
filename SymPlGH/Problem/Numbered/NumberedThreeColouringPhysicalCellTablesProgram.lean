module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixGlueSchedule
public import SymPlGH.Problem.Planar.PlanarThreeColouringPrismPhysicalFullMap
public import SymPlGH.Problem.Planar.PlanarThreeColouringBooleanCrossoverGuards
public import SymPlGH.Problem.Planar.PlanarPottsDartExpansionNumeric
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFilter
public import Mathlib.Tactic

/-!
# The fixed physical table inventory for the triangular planarizer

This is the first stage of the public physical compiler. It prints the
rotation and pairing rows of one guarded crossing for every requested
lower-triangular cell, and the rows of one full prism for every marked
cell. The two lists retain the checked cell order and coordinates. The
output is a table inventory, before any physical side gluing or optional
source-edge insertion. In particular, it makes no assertion about the
planarity or colouring count of an assembled grid.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringPhysicalCellTablesProgram

open SymPlGH.Problem
open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open Potts

abbrev N_numberedThreeColouringPhysicalCellTablesProgram := natBitEncoding
abbrev NL_numberedThreeColouringPhysicalCellTablesProgram := listBitEncoding N_numberedThreeColouringPhysicalCellTablesProgram
abbrev Rows_numberedThreeColouringPhysicalCellTablesProgram := prodBitEncoding NL_numberedThreeColouringPhysicalCellTablesProgram NL_numberedThreeColouringPhysicalCellTablesProgram
abbrev Cell_numberedThreeColouringPhysicalCellTablesProgram := prodBitEncoding N_numberedThreeColouringPhysicalCellTablesProgram N_numberedThreeColouringPhysicalCellTablesProgram
abbrev Mark_numberedThreeColouringPhysicalCellTablesProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalCellTablesProgram boolBitEncoding
abbrev Marks_numberedThreeColouringPhysicalCellTablesProgram := listBitEncoding Mark_numberedThreeColouringPhysicalCellTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalCellTablesProgram.CellRows := prodBitEncoding Cell_numberedThreeColouringPhysicalCellTablesProgram Rows_numberedThreeColouringPhysicalCellTablesProgram
open NumberedNumberedThreeColouringPhysicalCellTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalCellTablesProgram.CellRowsList := listBitEncoding CellRows
abbrev NumberedNumberedThreeColouringPhysicalCellTablesProgram.Packet := prodBitEncoding CellRowsList CellRowsList
abbrev Join_numberedThreeColouringPhysicalCellTablesProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalCellTablesProgram Cell_numberedThreeColouringPhysicalCellTablesProgram
abbrev Joins_numberedThreeColouringPhysicalCellTablesProgram := listBitEncoding Join_numberedThreeColouringPhysicalCellTablesProgram
abbrev Triple_numberedThreeColouringPhysicalCellTablesProgram := prodBitEncoding Cell_numberedThreeColouringPhysicalCellTablesProgram Join_numberedThreeColouringPhysicalCellTablesProgram
abbrev Triples_numberedThreeColouringPhysicalCellTablesProgram := listBitEncoding Triple_numberedThreeColouringPhysicalCellTablesProgram
abbrev NumberedNumberedThreeColouringPhysicalCellTablesProgram.GridResourceEncoding :=
  prodBitEncoding Marks_numberedThreeColouringPhysicalCellTablesProgram
    (prodBitEncoding Joins_numberedThreeColouringPhysicalCellTablesProgram
      (prodBitEncoding Joins_numberedThreeColouringPhysicalCellTablesProgram
        (prodBitEncoding Triples_numberedThreeColouringPhysicalCellTablesProgram Joins_numberedThreeColouringPhysicalCellTablesProgram)))
abbrev NumberedNumberedThreeColouringPhysicalCellTablesProgram.FullResourceEncoding :=
  prodBitEncoding GridResourceEncoding
    (prodBitEncoding Joins_numberedThreeColouringPhysicalCellTablesProgram Joins_numberedThreeColouringPhysicalCellTablesProgram)

/-- Both fixed maps are certified plane inputs before their rows are
exported. The Boolean flag in the source schedule is not a planarity
certificate for their subsequent gluing. -/
def fullPrismInput : PlanarPottsInput :=
  ⟨prismPhysicalFullCode, prismPhysicalFullCode_isPlane⟩

/-- The numeric tables of the full prism cell. -/
def fullPrismTables : List ℕ × List ℕ :=
  numericPottsTables fullPrismInput

/-- The numeric tables of the guarded crossing cell. -/
def guardedCrossingTables : List ℕ × List ℕ :=
  numericPottsTables booleanCrossGuardedInput

/-- First component: all crossing blocks. Second component: prism
blocks requested by true edge marks. These are independently numbered
fixed tables; joining their boundary ports is a separate construction. -/
abbrev PhysicalCellTablePacket :=
  List ((ℕ × ℕ) × (List ℕ × List ℕ)) ×
    List ((ℕ × ℕ) × (List ℕ × List ℕ))

/-- The table packet of the cells of the requests. -/
def cellTables (requests : List ((ℕ × ℕ) × Bool)) :
    PhysicalCellTablePacket :=
  (requests.map fun request =>
      (request.1, guardedCrossingTables),
    (requests.filter fun request => request.2).map fun request =>
      (request.1, fullPrismTables))

/-- The table packet of the cells of a graph. -/
noncomputable def graphCellTables (graph : NumberedThreeColouringGraph) :
    PhysicalCellTablePacket :=
  cellTables (graphHalfMatrixScheduleProgram.run graph)

noncomputable def crossingRowProgram :
    Program ((ℕ × ℕ) × Bool)
      ((ℕ × ℕ) × (List ℕ × List ℕ)) Mark_numberedThreeColouringPhysicalCellTablesProgram CellRows :=
  (projectFirst Cell_numberedThreeColouringPhysicalCellTablesProgram boolBitEncoding).fanout
    (constant Mark_numberedThreeColouringPhysicalCellTablesProgram Rows_numberedThreeColouringPhysicalCellTablesProgram guardedCrossingTables)

noncomputable def prismRowProgram :
    Program ((ℕ × ℕ) × Bool)
      ((ℕ × ℕ) × (List ℕ × List ℕ)) Mark_numberedThreeColouringPhysicalCellTablesProgram CellRows :=
  (projectFirst Cell_numberedThreeColouringPhysicalCellTablesProgram boolBitEncoding).fanout
    (constant Mark_numberedThreeColouringPhysicalCellTablesProgram Rows_numberedThreeColouringPhysicalCellTablesProgram fullPrismTables)

noncomputable def markedRequestProgram :
    Program (List ((ℕ × ℕ) × Bool))
      (List ((ℕ × ℕ) × Bool)) Marks_numberedThreeColouringPhysicalCellTablesProgram Marks_numberedThreeColouringPhysicalCellTablesProgram :=
  filterFramedList (projectSecond Cell_numberedThreeColouringPhysicalCellTablesProgram boolBitEncoding)

/-- Every copied constant row and every Boolean filter is accounted
for by structured standard-TM2 programs. -/
noncomputable def cellTablesProgram :
    Program (List ((ℕ × ℕ) × Bool))
      PhysicalCellTablePacket Marks_numberedThreeColouringPhysicalCellTablesProgram Packet :=
  (mapFramedList crossingRowProgram).fanout
    ((mapFramedList prismRowProgram).comp markedRequestProgram)

/-- Running `cellTablesProgram` on `requests` returns `cellTables requests`. -/
@[simp] theorem cellTablesProgram_run
    (requests : List ((ℕ × ℕ) × Bool)) :
    cellTablesProgram.run requests = cellTables requests := by
  have hcross : crossingRowProgram.run =
      (fun request => (request.1, guardedCrossingTables)) := by
    funext request
    simp [crossingRowProgram]
  have hprism : prismRowProgram.run =
      (fun request => (request.1, fullPrismTables)) := by
    funext request
    simp [prismRowProgram]
  have hmark : (projectSecond Cell_numberedThreeColouringPhysicalCellTablesProgram boolBitEncoding).run =
      (fun request : (ℕ × ℕ) × Bool => request.2) := rfl
  simp [cellTablesProgram, cellTables, markedRequestProgram,
    hcross, hprism, hmark]

/-- Source-paid compiler from the official unary-width numbered graph
word to the exact inventory of fixed physical map tables. -/
noncomputable def graphCellTablesProgram :
    Program NumberedThreeColouringGraph PhysicalCellTablePacket
      numberedThreeColouringBitEncoding Packet :=
  cellTablesProgram.comp graphHalfMatrixScheduleProgram

/-- Running `graphCellTablesProgram` on `graph` returns `graphCellTables graph`. -/
@[simp] theorem graphCellTablesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphCellTablesProgram.run graph = graphCellTables graph := by
  simp [graphCellTablesProgram, graphCellTables]

/-- Preserve all seven checked request families alongside the table
inventory. The first projection is exactly the source-paid
gluing packet; the second is the table inventory printed above. -/
abbrev PhysicalPreparationPacket :=
  FullGridResources × PhysicalCellTablePacket

/-- The polynomial-time program sending `graph` to `(fullGridResources graph, graphCellTables
    graph)`. -/
noncomputable def graphPhysicalPreparationProgram :
    Program NumberedThreeColouringGraph PhysicalPreparationPacket
      numberedThreeColouringBitEncoding
      (prodBitEncoding FullResourceEncoding Packet) :=
  graphFullGridResourcesProgram.fanout graphCellTablesProgram

/-- Running `graphPhysicalPreparationProgram` on `graph` returns `(fullGridResources graph,
    graphCellTables graph)`. -/
@[simp] theorem graphPhysicalPreparationProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphPhysicalPreparationProgram.run graph =
      (fullGridResources graph, graphCellTables graph) := by
  simp [graphPhysicalPreparationProgram]

/-- The number of darts in the copied blocks, before identifying any
of them, is at most 1070 per lower-triangular request. -/
def printedDartBudget (packet : PhysicalCellTablePacket) : ℕ :=
  740 * packet.1.length + 330 * packet.2.length

end SymPlGH.Problem.NumberedThreeColouringPhysicalCellTablesProgram
