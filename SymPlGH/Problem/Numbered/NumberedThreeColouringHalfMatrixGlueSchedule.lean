module

public import SymPlGH.Problem.Numbered.NumberedThreeColouringHalfMatrixSchedule
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import Mathlib.Tactic

/-!
# Source-paid gluing requests between adjacent half-matrix boxes

The lower-triangular crossing grid has two sorts of shared-side
signal joins: cells in consecutive rows of one column, and cells
in consecutive columns of one row. These are coordinate requests for
later physical gluing. The table here certifies their exact order and
source-paid enumeration; it does not assert any planar map surgery.
-/

@[expose] public section

namespace SymPlGH.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open SymPlGH.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

abbrev N_numberedThreeColouringHalfMatrixGlueSchedule := natBitEncoding
abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Cell := prodBitEncoding N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule
open NumberedNumberedThreeColouringHalfMatrixGlueSchedule
private abbrev Cells := listBitEncoding Cell
abbrev WithWidth := prodBitEncoding N_numberedThreeColouringHalfMatrixGlueSchedule Cell
abbrev WithWidths := listBitEncoding WithWidth
abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Join := prodBitEncoding Cell Cell
abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Joins := listBitEncoding Join
abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Triple := prodBitEncoding Cell Join
abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Triples := listBitEncoding Triple
abbrev Mark_numberedThreeColouringHalfMatrixGlueSchedule := prodBitEncoding Cell boolBitEncoding
abbrev Marks_numberedThreeColouringHalfMatrixGlueSchedule := listBitEncoding Mark_numberedThreeColouringHalfMatrixGlueSchedule

/-- One step down a column or rightward along a row. -/
def south (cell : ℕ × ℕ) : ℕ × ℕ :=
  (cell.1 + 1, cell.2)

/-- The cell to the east. -/
def east (cell : ℕ × ℕ) : ℕ × ℕ :=
  (cell.1, cell.2 + 1)

noncomputable def southProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) Cell Cell :=
  ((successor.comp (projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule)).fanout
    (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule)).transport south
      (by rintro ⟨i, j⟩; rfl)

noncomputable def eastProgram :
    Program (ℕ × ℕ) (ℕ × ℕ) Cell Cell :=
  ((projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule).fanout
    (successor.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule))).transport east
      (by rintro ⟨i, j⟩; rfl)

@[simp] theorem southProgram_run (cell : ℕ × ℕ) :
    southProgram.run cell = south cell := rfl

@[simp] theorem eastProgram_run (cell : ℕ × ℕ) :
    eastProgram.run cell = east cell := rfl

/-- Retain the binary version of the physically supplied unary width
with every generated grid cell. -/
noncomputable def cellsWithWidthProgram :
    Program ℕ (List (ℕ × (ℕ × ℕ)))
      unaryNatBitEncoding WithWidths :=
  (retainedWordRow (Program.identity WithWidth)).comp
    (unaryToBinary.fanout halfMatrixCellsProgram)

/-- Running `cellsWithWidthProgram` on `n` returns `(halfMatrixCells n).map fun cell => (n, cell)`. -/
@[simp] theorem cellsWithWidthProgram_run (n : ℕ) :
    cellsWithWidthProgram.run n =
      (halfMatrixCells n).map fun cell => (n, cell) := by
  simp [cellsWithWidthProgram]

/-- The southern neighbor is a real cell exactly when the next row
is still inside the unary vertex budget. -/
noncomputable def hasSouthProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let width := projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule Cell
  let row := (projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule).comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell)
  exact lessThan.comp ((successor.comp row).fanout width)

@[simp] theorem hasSouthProgram_run (n : ℕ) (cell : ℕ × ℕ) :
    hasSouthProgram.run (n, cell) = decide (cell.1 + 1 < n) := by
  rcases cell with ⟨i, j⟩
  simp [hasSouthProgram]

/-- The eastern neighbor is a real cell exactly when the next
column remains strictly below the diagonal. -/
noncomputable def hasEastProgram :
    Program (ℕ × ℕ) Bool Cell boolBitEncoding :=
  lessThan.comp
    ((successor.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule)).fanout
      (projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule))

@[simp] theorem hasEastProgram_run (cell : ℕ × ℕ) :
    hasEastProgram.run cell = decide (cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [hasEastProgram]

noncomputable def southJoinProgram :
    Program (ℕ × (ℕ × ℕ)) ((ℕ × ℕ) × (ℕ × ℕ))
      WithWidth Join := by
  let cell := projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell
  exact cell.fanout (southProgram.comp cell)

noncomputable def eastJoinProgram :
    Program (ℕ × ℕ) ((ℕ × ℕ) × (ℕ × ℕ))
      Cell Join :=
  (Program.identity Cell).fanout eastProgram

@[simp] theorem southJoinProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    southJoinProgram.run (n, cell) = (cell, south cell) := by
  simp [southJoinProgram]

@[simp] theorem eastJoinProgram_run (cell : ℕ × ℕ) :
    eastJoinProgram.run cell = (cell, east cell) := by
  simp [eastJoinProgram]

/-- Strictly valid shared-side requests, in row-major source-cell
order. A cell can contribute one south join and one east join. -/
def southJoins (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell => cell.1 + 1 < n).map
    fun cell => (cell, south cell)

/-- The east gluing requests of the half matrix. -/
def eastJoins (n : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell => cell.2 + 1 < cell.1).map
    fun cell => (cell, east cell)

/-- The polynomial-time program sending `n` to `southJoins n`. -/
noncomputable def southJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList southJoinProgram).comp
    ((filterFramedList hasSouthProgram).comp
      cellsWithWidthProgram)

/-- The polynomial-time program sending `n` to `eastJoins n`. -/
noncomputable def eastJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList eastJoinProgram).comp
    ((filterFramedList hasEastProgram).comp
      halfMatrixCellsProgram)

/-- Running `southJoinsProgram` on `n` returns `southJoins n`. -/
@[simp] theorem southJoinsProgram_run (n : ℕ) :
    southJoinsProgram.run n = southJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasSouthProgram.run input) =
      (fun input => decide (input.2.1 + 1 < input.1)) := by
    funext ⟨width, cell⟩
    exact hasSouthProgram_run width cell
  simp [southJoinsProgram, southJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def,
    hpred]

/-- Running `eastJoinsProgram` on `n` returns `eastJoins n`. -/
@[simp] theorem eastJoinsProgram_run (n : ℕ) :
    eastJoinsProgram.run n = eastJoins n := by
  have hpred : hasEastProgram.run =
      (fun cell : ℕ × ℕ => decide (cell.2 + 1 < cell.1)) := by
    funext cell
    exact hasEastProgram_run cell
  have hjoin : eastJoinProgram.run =
      (fun cell : ℕ × ℕ => (cell, east cell)) := by
    funext cell
    exact eastJoinProgram_run cell
  simp [eastJoinsProgram, eastJoins, hpred, hjoin]

/-- A south request joins exactly two consecutive boxes in one
column; both boxes are valid lower-triangular cells. -/
theorem southJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i + 1, j)) ∈ southJoins n ↔
      j < i ∧ i + 1 < n := by
  simp [southJoins, south, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

/-- An east request joins exactly two consecutive boxes in one row. -/
theorem eastJoins_mem_iff (n i j : ℕ) :
    ((i, j), (i, j + 1)) ∈ eastJoins n ↔
      j + 1 < i ∧ i < n := by
  simp [eastJoins, east, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

/-- A palette-reference duplicator is needed where a box has both
its southern and eastern neighbors. The three requested cells form
the local L-shaped pattern named in Barbanchon's grid. -/
noncomputable def hasPaletteTripleProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)
  exact both.comp flags

@[simp] theorem hasPaletteTripleProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    hasPaletteTripleProgram.run (n, cell) =
      decide (cell.1 + 1 < n ∧ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [hasPaletteTripleProgram]

noncomputable def paletteTripleProgram :
    Program (ℕ × (ℕ × ℕ))
      ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))
      WithWidth Triple := by
  let cell := projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell
  exact cell.fanout
    ((southProgram.comp cell).fanout (eastProgram.comp cell))

@[simp] theorem paletteTripleProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteTripleProgram.run (n, cell) =
      (cell, (south cell, east cell)) := by
  simp [paletteTripleProgram]

/-- The palette triples of the diagonal cells. -/
def paletteTriples (n : ℕ) :
    List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.1 + 1 < n ∧ cell.2 + 1 < cell.1)).map
      fun cell => (cell, (south cell, east cell))

/-- The polynomial-time program sending `n` to `paletteTriples n`. -/
noncomputable def paletteTriplesProgram :
    Program ℕ
      (List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))))
      unaryNatBitEncoding Triples :=
  (mapFramedList paletteTripleProgram).comp
    ((filterFramedList hasPaletteTripleProgram).comp
      cellsWithWidthProgram)

/-- Running `paletteTriplesProgram` on `n` returns `paletteTriples n`. -/
@[simp] theorem paletteTriplesProgram_run (n : ℕ) :
    paletteTriplesProgram.run n = paletteTriples n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasPaletteTripleProgram.run input) =
      (fun input => decide
        (input.2.1 + 1 < input.1 ∧
         input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact hasPaletteTripleProgram_run width cell
  simp [paletteTriplesProgram, paletteTriples,
    cellsWithWidthProgram_run, List.filter_map,
    List.map_map, Function.comp_def, hpred]

/-- Boundary junctions have only two neighboring crossing boxes.
The paper's figure includes pair duplicators along these margins;
without them, the interior triples leave some palette references
independent. -/
noncomputable def paletteSouthBoundaryPredicate :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let select := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && !pair.2)
  exact select.comp flags

@[simp] theorem paletteSouthBoundaryPredicate_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteSouthBoundaryPredicate.run (n, cell) =
      decide (cell.1 + 1 < n ∧ ¬ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [paletteSouthBoundaryPredicate]
  by_cases hi : i + 1 < n <;>
    by_cases hj : j + 1 < i <;>
      simp [hi, hj]; omega

noncomputable def paletteEastBoundaryPredicate :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let eastFlag := hasEastProgram.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell)
  let flags := hasSouthProgram.fanout eastFlag
  let select := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => !pair.1 && pair.2)
  exact select.comp flags

@[simp] theorem paletteEastBoundaryPredicate_run
    (n : ℕ) (cell : ℕ × ℕ) :
    paletteEastBoundaryPredicate.run (n, cell) =
      decide (¬ cell.1 + 1 < n ∧ cell.2 + 1 < cell.1) := by
  rcases cell with ⟨i, j⟩
  simp [paletteEastBoundaryPredicate]
  by_cases hi : i + 1 < n <;>
    by_cases hj : j + 1 < i <;>
      simp [hi, hj]; omega

/-- The south boundary joins of the palette. -/
def paletteSouthBoundaryJoins (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.1 + 1 < n ∧ ¬ cell.2 + 1 < cell.1)).map
      fun cell => (cell, south cell)

/-- The east boundary joins of the palette. -/
def paletteEastBoundaryJoins (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (¬ cell.1 + 1 < n ∧ cell.2 + 1 < cell.1)).map
      fun cell => (cell, east cell)

/-- The polynomial-time program sending `n` to `paletteSouthBoundaryJoins n`. -/
noncomputable def paletteSouthBoundaryJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList southJoinProgram).comp
    ((filterFramedList paletteSouthBoundaryPredicate).comp
      cellsWithWidthProgram)

/-- The polynomial-time program sending `n` to `paletteEastBoundaryJoins n`. -/
noncomputable def paletteEastBoundaryJoinsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList
    (eastJoinProgram.comp (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell))).comp
    ((filterFramedList paletteEastBoundaryPredicate).comp
      cellsWithWidthProgram)

/-- Running `paletteSouthBoundaryJoinsProgram` on `n` returns `paletteSouthBoundaryJoins n`. -/
@[simp] theorem paletteSouthBoundaryJoinsProgram_run (n : ℕ) :
    paletteSouthBoundaryJoinsProgram.run n =
      paletteSouthBoundaryJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      paletteSouthBoundaryPredicate.run input) =
      (fun input => decide
        (input.2.1 + 1 < input.1 ∧
         ¬ input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact paletteSouthBoundaryPredicate_run width cell
  simp [paletteSouthBoundaryJoinsProgram,
    paletteSouthBoundaryJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def, hpred]

/-- Running `paletteEastBoundaryJoinsProgram` on `n` returns `paletteEastBoundaryJoins n`. -/
@[simp] theorem paletteEastBoundaryJoinsProgram_run (n : ℕ) :
    paletteEastBoundaryJoinsProgram.run n =
      paletteEastBoundaryJoins n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      paletteEastBoundaryPredicate.run input) =
      (fun input => decide
        (¬ input.2.1 + 1 < input.1 ∧
         input.2.2 + 1 < input.2.1)) := by
    funext ⟨width, cell⟩
    exact paletteEastBoundaryPredicate_run width cell
  simp [paletteEastBoundaryJoinsProgram,
    paletteEastBoundaryJoins, cellsWithWidthProgram_run,
    List.filter_map, List.map_map, Function.comp_def, hpred]

/-- The diagonal bends connect consecutive subdiagonal cells. In
Barbanchon's indexing these identify the northern terminal of
`B_(i+1,i)` with the eastern terminal of `B_(i,i-1)`; here all
indices are zero-based. -/
noncomputable def hasDiagonalTurnProgram :
    Program (ℕ × (ℕ × ℕ)) Bool WithWidth boolBitEncoding := by
  let cell := projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell
  let row := (projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule).comp cell
  let column := (projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule).comp cell
  let adjacent := equal.comp
    ((successor.comp column).fanout row)
  let flags := adjacent.fanout hasSouthProgram
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun pair : Bool × Bool => pair.1 && pair.2)
  exact both.comp flags

@[simp] theorem hasDiagonalTurnProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    hasDiagonalTurnProgram.run (n, cell) =
      decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n) := by
  rcases cell with ⟨i, j⟩
  simp [hasDiagonalTurnProgram]

noncomputable def diagonalTurnProgram :
    Program (ℕ × (ℕ × ℕ)) ((ℕ × ℕ) × (ℕ × ℕ))
      WithWidth Join := by
  let cell := projectSecond N_numberedThreeColouringHalfMatrixGlueSchedule Cell
  let row := (projectFirst N_numberedThreeColouringHalfMatrixGlueSchedule N_numberedThreeColouringHalfMatrixGlueSchedule).comp cell
  let next := (successor.comp row).fanout row
  exact next.fanout cell

@[simp] theorem diagonalTurnProgram_run
    (n : ℕ) (cell : ℕ × ℕ) :
    diagonalTurnProgram.run (n, cell) =
      ((cell.1 + 1, cell.1), cell) := by
  rcases cell with ⟨i, j⟩
  simp [diagonalTurnProgram]

/-- The turn requests at the diagonal cells. -/
def diagonalTurns (n : ℕ) :
    List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((halfMatrixCells n).filter fun cell =>
    decide (cell.2 + 1 = cell.1 ∧ cell.1 + 1 < n)).map
      fun cell => ((cell.1 + 1, cell.1), cell)

/-- The polynomial-time program sending `n` to `diagonalTurns n`. -/
noncomputable def diagonalTurnsProgram :
    Program ℕ (List ((ℕ × ℕ) × (ℕ × ℕ)))
      unaryNatBitEncoding Joins :=
  (mapFramedList diagonalTurnProgram).comp
    ((filterFramedList hasDiagonalTurnProgram).comp
      cellsWithWidthProgram)

/-- Running `diagonalTurnsProgram` on `n` returns `diagonalTurns n`. -/
@[simp] theorem diagonalTurnsProgram_run (n : ℕ) :
    diagonalTurnsProgram.run n = diagonalTurns n := by
  have hpred : (fun input : ℕ × (ℕ × ℕ) =>
      hasDiagonalTurnProgram.run input) =
      (fun input => decide
        (input.2.2 + 1 = input.2.1 ∧
         input.2.1 + 1 < input.1)) := by
    funext ⟨width, cell⟩
    exact hasDiagonalTurnProgram_run width cell
  simp [diagonalTurnsProgram, diagonalTurns,
    cellsWithWidthProgram_run, List.filter_map,
    List.map_map, Function.comp_def, hpred]

/-- `((i + 1, i), (i, j))` is a diagonal turn exactly when `j + 1 = i` and `i + 1 < n`. -/
theorem diagonalTurns_mem_iff (n i j : ℕ) :
    ((i + 1, i), (i, j)) ∈ diagonalTurns n ↔
      j + 1 = i ∧ i + 1 < n := by
  simp [diagonalTurns, List.mem_map,
    halfMatrixCells_mem_iff]
  omega

/-- All combinatorial resources for the paper's lower-triangular
crossing grid, in one explicit output type. -/
abbrev GridResources :=
  List ((ℕ × ℕ) × Bool) ×
    (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
        (List ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
          List ((ℕ × ℕ) × (ℕ × ℕ)))))

abbrev NumberedNumberedThreeColouringHalfMatrixGlueSchedule.Resources :=
  prodBitEncoding Marks_numberedThreeColouringHalfMatrixGlueSchedule
    (prodBitEncoding Joins
      (prodBitEncoding Joins
        (prodBitEncoding Triples Joins)))

/-- The grid resources of a graph. -/
def gridResources (graph : NumberedThreeColouringGraph) :
    GridResources :=
  (halfMatrixSchedule graph.vertexCount
      (graph.edges.map fun edge => (edge.1.val, edge.2.val)),
   (southJoins graph.vertexCount,
    (eastJoins graph.vertexCount,
     (paletteTriples graph.vertexCount,
      diagonalTurns graph.vertexCount))))

noncomputable def graphUnaryWidthProgram :
    Program NumberedThreeColouringGraph ℕ
      numberedThreeColouringBitEncoding unaryNatBitEncoding :=
  (projectFirst unaryNatBitEncoding (listBitEncoding N_numberedThreeColouringHalfMatrixGlueSchedule)).comp
    NumberedThreeColouringPublicParser.graphUnaryFieldsProgram

@[simp] theorem graphUnaryWidthProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphUnaryWidthProgram.run graph = graph.vertexCount := by
  simp [graphUnaryWidthProgram]

/-- The complete graph-to-grid combinatorial packet. Its requested
boxes, shared-side joins, palette duplicators and diagonal turns
are all printed by compositional standard-TM2 programs. -/
noncomputable def graphGridResourcesProgram :
    Program NumberedThreeColouringGraph GridResources
      numberedThreeColouringBitEncoding Resources := by
  let south := southJoinsProgram.comp graphUnaryWidthProgram
  let east := eastJoinsProgram.comp graphUnaryWidthProgram
  let palettes := paletteTriplesProgram.comp graphUnaryWidthProgram
  let turns := diagonalTurnsProgram.comp graphUnaryWidthProgram
  exact graphHalfMatrixScheduleProgram.fanout
    (south.fanout (east.fanout (palettes.fanout turns)))

/-- Running `graphGridResourcesProgram` on `graph` returns `gridResources graph`. -/
@[simp] theorem graphGridResourcesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphGridResourcesProgram.run graph =
      gridResources graph := by
  simp [graphGridResourcesProgram, gridResources]

/-- The complete palette packet extends the interior resources by
the two boundary duplicator families. The `gridResources`
packet is its first component. -/
abbrev FullGridResources :=
  GridResources ×
    (List ((ℕ × ℕ) × (ℕ × ℕ)) ×
      List ((ℕ × ℕ) × (ℕ × ℕ)))

abbrev FullResources :=
  prodBitEncoding Resources (prodBitEncoding Joins Joins)

/-- The grid resources of a graph with the palette boundary joins. -/
def fullGridResources (graph : NumberedThreeColouringGraph) :
    FullGridResources :=
  (gridResources graph,
    (paletteSouthBoundaryJoins graph.vertexCount,
     paletteEastBoundaryJoins graph.vertexCount))

/-- The polynomial-time program sending `graph` to `fullGridResources graph`. -/
noncomputable def graphFullGridResourcesProgram :
    Program NumberedThreeColouringGraph FullGridResources
      numberedThreeColouringBitEncoding FullResources :=
  graphGridResourcesProgram.fanout
    ((paletteSouthBoundaryJoinsProgram.comp
      graphUnaryWidthProgram).fanout
      (paletteEastBoundaryJoinsProgram.comp
        graphUnaryWidthProgram))

/-- Running `graphFullGridResourcesProgram` on `graph` returns `fullGridResources graph`. -/
@[simp] theorem graphFullGridResourcesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphFullGridResourcesProgram.run graph =
      fullGridResources graph := by
  simp [graphFullGridResourcesProgram, fullGridResources]

end SymPlGH.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
