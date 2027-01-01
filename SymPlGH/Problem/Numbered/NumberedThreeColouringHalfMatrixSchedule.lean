module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringEndpointPairsProgram
public import SymPlGH.Problem.Numbered.NumberedThreeColouringUnaryFieldsParser
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.Natural
public import Mathlib.Tactic

/-!
# Source-paid lower-triangular adjacency-grid schedule

Barbanchon's unrestricted planarization places one crossing box in
each cell `(i,j)` of the lower-triangular half adjacency matrix,
where `j < i < vertexCount`. The public vertex count is unary. This
module prints that exact ordered cell list using framed Cartesian
enumeration and a checked binary comparison. It makes no physical
planarity claim.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHalfMatrixSchedule

open SymPlGH.Complexity.Structured

abbrev N_numberedThreeColouringHalfMatrixSchedule := natBitEncoding
abbrev NumberedNumberedThreeColouringHalfMatrixSchedule.Pair := prodBitEncoding N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule
open NumberedNumberedThreeColouringHalfMatrixSchedule
abbrev NumberedNumberedThreeColouringHalfMatrixSchedule.Pairs := listBitEncoding Pair
abbrev NumberedNumberedThreeColouringHalfMatrixSchedule.Candidate := prodBitEncoding Pair Pair
abbrev B_numberedThreeColouringHalfMatrixSchedule := boolBitEncoding

/-- Row-major lower-triangular grid cells, using zero-based source
vertex indices. -/
def halfMatrixCells (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun i =>
    (List.range n).map fun j => (i, j)).filter
      (fun cell => decide (cell.2 < cell.1))

noncomputable def strictLowerPredicate :
    Program (ℕ × ℕ) Bool Pair boolBitEncoding :=
  lessThan.comp
    ((projectSecond N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule).fanout (projectFirst N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule))

@[simp] theorem strictLowerPredicate_run (i j : ℕ) :
    strictLowerPredicate.run (i, j) = decide (j < i) := by
  simp [strictLowerPredicate]

/-- Every candidate is generated from two physical unary markers;
the strict comparison removes the diagonal and upper triangle. -/
noncomputable def halfMatrixCellsProgram :
    Program ℕ (List (ℕ × ℕ)) unaryNatBitEncoding Pairs := by
  let all := (cartesianFramedList N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule).comp
    (unaryRange.fanout unaryRange)
  exact (filterFramedList strictLowerPredicate).comp all

/-- Running `halfMatrixCellsProgram` on `n` returns `halfMatrixCells n`. -/
@[simp] theorem halfMatrixCellsProgram_run (n : ℕ) :
    halfMatrixCellsProgram.run n = halfMatrixCells n := by
  have hpred : strictLowerPredicate.run =
      (fun cell : ℕ × ℕ => decide (cell.2 < cell.1)) := by
    funext ⟨i, j⟩
    exact strictLowerPredicate_run i j
  simp [halfMatrixCellsProgram, halfMatrixCells,
    List.flatMap, List.map_map, hpred]

/-- The list contains precisely the positions of the strict lower
half of the `n × n` adjacency matrix. -/
theorem halfMatrixCells_mem_iff (n i j : ℕ) :
    (i, j) ∈ halfMatrixCells n ↔
      j < i ∧ i < n := by
  simp [halfMatrixCells, List.mem_flatMap]
  omega

/-- Every lower-triangular grid position occurs once. -/
theorem halfMatrixCells_nodup (n : ℕ) :
    (halfMatrixCells n).Nodup := by
  apply List.Nodup.filter
  simpa [List.product, SProd.sprod] using
    (List.nodup_range (n := n)).product
      (List.nodup_range (n := n))

/-- An ordered source edge occupies a lower-triangular cell when its
two endpoints are the cell's two vertex labels, in either order. -/
def edgeMatchesCell (cell edge : ℕ × ℕ) : Bool :=
  (decide (cell.1 = edge.1) && decide (cell.2 = edge.2)) ||
    (decide (cell.1 = edge.2) && decide (cell.2 = edge.1))

/-- An edge matches a cell exactly when it equals the cell or its reversal. -/
theorem edgeMatchesCell_eq_true_iff (cell edge : ℕ × ℕ) :
    edgeMatchesCell cell edge = true ↔
      (edge = cell ∨ edge = (cell.2, cell.1)) := by
  rcases cell with ⟨i, j⟩
  rcases edge with ⟨a, b⟩
  simp [edgeMatchesCell, Prod.mk.injEq]
  omega

/-- Four binary equality tests followed by a fixed Boolean table.
The operation reads one physical edge frame and one cell frame. -/
noncomputable def edgeMatchesCellProgram :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool Candidate B_numberedThreeColouringHalfMatrixSchedule := by
  let cell := projectFirst Pair Pair
  let edge := projectSecond Pair Pair
  let first (program : Program _ _ Candidate Pair) :=
    (projectFirst N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule).comp program
  let second (program : Program _ _ Candidate Pair) :=
    (projectSecond N_numberedThreeColouringHalfMatrixSchedule N_numberedThreeColouringHalfMatrixSchedule).comp program
  let ia := equal.comp ((first cell).fanout (first edge))
  let jb := equal.comp ((second cell).fanout (second edge))
  let ib := equal.comp ((first cell).fanout (second edge))
  let ja := equal.comp ((second cell).fanout (first edge))
  let flags := (ia.fanout jb).fanout (ib.fanout ja)
  let table := ofFiniteDomain
    (prodBitEncoding (prodBitEncoding B_numberedThreeColouringHalfMatrixSchedule B_numberedThreeColouringHalfMatrixSchedule) (prodBitEncoding B_numberedThreeColouringHalfMatrixSchedule B_numberedThreeColouringHalfMatrixSchedule))
    B_numberedThreeColouringHalfMatrixSchedule (fun p : (Bool × Bool) × (Bool × Bool) =>
      (p.1.1 && p.1.2) || (p.2.1 && p.2.2))
  exact (table.comp flags).transport
    (fun input => edgeMatchesCell input.1 input.2)
    (by
      rintro ⟨⟨i, j⟩, ⟨a, b⟩⟩
      simp [edgeMatchesCell, table, flags, ia, jb, ib, ja,
        cell, edge, first, second])

/-- Running `edgeMatchesCellProgram` on `(cell, edge)` returns `edgeMatchesCell cell edge`. -/
@[simp] theorem edgeMatchesCellProgram_run
    (cell edge : ℕ × ℕ) :
    edgeMatchesCellProgram.run (cell, edge) =
      edgeMatchesCell cell edge := rfl

/-- A cell is marked if one of the physically supplied source edge
occurrences occupies it. The program preserves duplicates in its
scan but records only the Boolean adjacency bit. -/
noncomputable def cellOccupiedProgram :
    Program ((ℕ × ℕ) × List (ℕ × ℕ)) Bool
      (prodBitEncoding Pair Pairs) B_numberedThreeColouringHalfMatrixSchedule :=
  anyBoolFramedListProgram.comp
    (retainedWordRow edgeMatchesCellProgram)

/-- Some edge of the graph matches the cell. -/
def cellOccupied (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  (edges.map (edgeMatchesCell cell)).foldl (fun acc flag => acc || flag) false

/-- Running `cellOccupiedProgram` on `(cell, edges)` returns `cellOccupied cell edges`. -/
@[simp] theorem cellOccupiedProgram_run
    (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) :
    cellOccupiedProgram.run (cell, edges) =
      cellOccupied cell edges := by
  simp [cellOccupiedProgram, cellOccupied]

/-- A cell is occupied exactly when its edge is present. -/
theorem cellOccupied_eq_true_iff
    (cell : ℕ × ℕ) (edges : List (ℕ × ℕ)) :
    cellOccupied cell edges = true ↔
      ∃ edge ∈ edges,
        edge = cell ∨ edge = (cell.2, cell.1) := by
  change anyBoolFramedListProgram.run
      (edges.map (edgeMatchesCell cell)) = true ↔ _
  rw [anyBoolFramedListProgram_eq_true_iff]
  simp [List.mem_map, edgeMatchesCell_eq_true_iff]

abbrev NumberedNumberedThreeColouringHalfMatrixSchedule.Mark := prodBitEncoding Pair B_numberedThreeColouringHalfMatrixSchedule
abbrev NumberedNumberedThreeColouringHalfMatrixSchedule.Marks := listBitEncoding Mark

/-- Pair each physical cell with the exact adjacency bit obtained by
scanning the complete framed edge list. -/
noncomputable def markCellProgram :
    Program (List (ℕ × ℕ) × (ℕ × ℕ))
      ((ℕ × ℕ) × Bool)
      (prodBitEncoding Pairs Pair) Mark := by
  let cell := projectSecond Pairs Pair
  let occupied := cellOccupiedProgram.comp
    (swapProduct Pairs Pair)
  exact cell.fanout occupied

/-- Running `markCellProgram` on `(edges, cell)` returns `(cell, cellOccupied cell edges)`. -/
@[simp] theorem markCellProgram_run
    (edges : List (ℕ × ℕ)) (cell : ℕ × ℕ) :
    markCellProgram.run (edges, cell) =
      (cell, cellOccupied cell edges) := by
  simp [markCellProgram]

/-- Retain the whole ordered source edge list while marking every
cell of a supplied lower-triangular list. -/
noncomputable def markCellsProgram :
    Program (List (ℕ × ℕ) × List (ℕ × ℕ))
      (List ((ℕ × ℕ) × Bool))
      (prodBitEncoding Pairs Pairs) Marks :=
  retainedWordRow markCellProgram

/-- Running `markCellsProgram` on `(edges, cells)` returns `cells.map fun cell => (cell,
    cellOccupied cell edges)`. -/
@[simp] theorem markCellsProgram_run
    (edges cells : List (ℕ × ℕ)) :
    markCellsProgram.run (edges, cells) =
      cells.map fun cell => (cell, cellOccupied cell edges) := by
  simp [markCellsProgram]

/-- The canonical half-matrix crossing-grid request table. Every
cell receives exactly one requested box and a Boolean instruction
for the optional source edge between its two crossing wires. -/
def halfMatrixSchedule (n : ℕ) (edges : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × Bool) :=
  (halfMatrixCells n).map fun cell =>
    (cell, cellOccupied cell edges)

/-- Generate the complete table from the public numbered graph word.
The unary width, complete edge list, pair grouping, Cartesian grid,
and membership scan each carry a standard-TM2 polynomial-time witness. -/
noncomputable def graphHalfMatrixScheduleProgram :
    Program NumberedThreeColouringGraph
      (List ((ℕ × ℕ) × Bool))
      numberedThreeColouringBitEncoding Marks := by
  let unaryWidth :=
    (projectFirst unaryNatBitEncoding (listBitEncoding N_numberedThreeColouringHalfMatrixSchedule)).comp
      NumberedThreeColouringPublicParser.graphUnaryFieldsProgram
  let cells := halfMatrixCellsProgram.comp unaryWidth
  let edges :=
    NumberedThreeColouringPublicParser.graphEndpointPairsProgram
  exact markCellsProgram.comp (edges.fanout cells)

/-- The schedule program computes the lower-triangular adjacency-grid schedule of a graph. -/
@[simp] theorem graphHalfMatrixScheduleProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHalfMatrixScheduleProgram.run graph =
      halfMatrixSchedule graph.vertexCount
        (graph.edges.map fun edge => (edge.1.val, edge.2.val)) := by
  simp [graphHalfMatrixScheduleProgram,
    halfMatrixSchedule,
    NumberedThreeColouringPublicParser.endpointPairs_numericEndpoints]

end SymPlGH.Problem.NumberedThreeColouringHalfMatrixSchedule
