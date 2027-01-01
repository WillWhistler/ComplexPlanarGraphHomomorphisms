module

public import SymPlGH.Core.Boolean.BooleanAlternatingMatrixPivot
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# A costed Boolean alternating-matrix pivot

The public matrix is a physically framed list of physically framed bit
rows. Pivot coordinates and requested output coordinates are binary
natural numbers. Every requested output cell performs five bounded
matrix lookups and one fixed Boolean calculation. The requests are
another physically framed list, so the number of produced entries is
source-paid. A missing row or column reads as false.

For a square alternating matrix and a pivot entry equal to one, the
semantic update is exactly the residual pairing from
`BooleanAlternatingMatrixPivot`. This module implements one pivot;
pivot search and recursive elimination remain separate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open LinearMap (BilinForm)

/-- A physically framed binary matrix. -/
abbrev BooleanMatrix := List (List Bool)

/-- A binary encoded row-column position. -/
abbrev BooleanMatrixPosition := ℕ × ℕ

/-- The bit encoding of `BooleanMatrix`. -/
abbrev booleanMatrixEncoding : BitEncoding BooleanMatrix :=
  listBitEncoding (listBitEncoding boolBitEncoding)

/-- The bit encoding of `BooleanMatrixPosition`, as pairs of `natBitEncoding` and `natBitEncoding`. -/
abbrev booleanMatrixPositionEncoding :
    BitEncoding BooleanMatrixPosition :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Total matrix entry lookup; malformed or short rows default to zero. -/
def booleanMatrixGet
    (matrix : BooleanMatrix)
    (position : BooleanMatrixPosition) : Bool :=
  (matrix[position.1]?.getD [])[position.2]?.getD false

/-- Two nested standard indexed framed-list selection machines. -/
noncomputable def booleanMatrixGetProgram :
    Program (BooleanMatrixPosition × BooleanMatrix) Bool
      (prodBitEncoding booleanMatrixPositionEncoding
        booleanMatrixEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let R := listBitEncoding boolBitEncoding
  let M := booleanMatrixEncoding
  let I := prodBitEncoding P M
  let position : Program (BooleanMatrixPosition × BooleanMatrix)
      BooleanMatrixPosition I P := projectFirst P M
  let matrix : Program (BooleanMatrixPosition × BooleanMatrix)
      BooleanMatrix I M := projectSecond P M
  let rowIndex := (projectFirst N N).comp position
  let colIndex := (projectSecond N N).comp position
  let row := (selectFramedListGetD R []).comp
    (rowIndex.fanout matrix)
  exact ((selectFramedListGetD boolBitEncoding false).comp
    (colIndex.fanout row)).transport
      (fun input => booleanMatrixGet input.2 input.1)
      (fun _ => rfl)

/-- The program reads the matrix entry at the position. -/
@[simp] theorem booleanMatrixGetProgram_run
    (matrix : BooleanMatrix)
    (position : BooleanMatrixPosition) :
    booleanMatrixGetProgram.run (position, matrix) =
      booleanMatrixGet matrix position := rfl

/-- The pivot and matrix are retained while one output position is read. -/
abbrev BooleanPivotContext :=
  BooleanMatrixPosition × BooleanMatrix

/-- The bit encoding of `BooleanPivotContext`, as pairs of `booleanMatrixPositionEncoding` and
    `booleanMatrixEncoding`. -/
abbrev booleanPivotContextEncoding :
    BitEncoding BooleanPivotContext :=
  prodBitEncoding booleanMatrixPositionEncoding
    booleanMatrixEncoding

/-- The exact Boolean update of one requested matrix position. -/
def booleanPivotCell
    (context : BooleanPivotContext)
    (position : BooleanMatrixPosition) : Bool :=
  let pivot := context.1
  let matrix := context.2
  let i := position.1
  let j := position.2
  booleanPivotEntry
    (booleanMatrixGet matrix (i, j))
    (booleanMatrixGet matrix (i, pivot.2))
    (booleanMatrixGet matrix (pivot.1, j))
    (booleanMatrixGet matrix (i, pivot.1))
    (booleanMatrixGet matrix (pivot.2, j))

/-- Standard-TM2 one-cell pivot: all five reads are composed from the
same physical matrix input, followed by a finite Boolean lookup. -/
noncomputable def booleanPivotCellProgram :
    Program
      (BooleanPivotContext × BooleanMatrixPosition)
      Bool
      (prodBitEncoding booleanPivotContextEncoding
        booleanMatrixPositionEncoding)
      boolBitEncoding := by
  let N := natBitEncoding
  let P := booleanMatrixPositionEncoding
  let M := booleanMatrixEncoding
  let C := booleanPivotContextEncoding
  let I := prodBitEncoding C P
  let context : Program
      (BooleanPivotContext × BooleanMatrixPosition)
      BooleanPivotContext I C := projectFirst C P
  let position : Program
      (BooleanPivotContext × BooleanMatrixPosition)
      BooleanMatrixPosition I P := projectSecond C P
  let pivot := (projectFirst P M).comp context
  let matrix := (projectSecond P M).comp context
  let i := (projectFirst N N).comp position
  let j := (projectSecond N N).comp position
  let p := (projectFirst N N).comp pivot
  let q := (projectSecond N N).comp pivot
  let lookup (row col : Program
      (BooleanPivotContext × BooleanMatrixPosition)
      ℕ I N) :
      Program (BooleanPivotContext × BooleanMatrixPosition)
        Bool I boolBitEncoding :=
    booleanMatrixGetProgram.comp
      ((row.fanout col).fanout matrix)
  let aij := lookup i j
  let aiq := lookup i q
  let apj := lookup p j
  let aip := lookup i p
  let aqj := lookup q j
  let B := boolBitEncoding
  let BB := prodBitEncoding B B
  let BBB := prodBitEncoding B BB
  let five := prodBitEncoding BB BBB
  let calculate : Program
      ((Bool × Bool) × (Bool × (Bool × Bool))) Bool
      five B :=
    ofFiniteDomain five B
      (fun bits => booleanPivotEntry
        bits.1.1 bits.1.2 bits.2.1 bits.2.2.1 bits.2.2.2)
  exact (calculate.comp
    ((aij.fanout aiq).fanout
      (apj.fanout (aip.fanout aqj)))).transport
        (fun input => booleanPivotCell input.1 input.2)
        (fun _ => rfl)

/-- The program computes the pivot-updated cell at the position. -/
@[simp] theorem booleanPivotCellProgram_run
    (context : BooleanPivotContext)
    (position : BooleanMatrixPosition) :
    booleanPivotCellProgram.run (context, position) =
      booleanPivotCell context position := rfl

/-- Produce one transformed matrix entry for every physically supplied
request, retaining the pivot context once across all calls. -/
noncomputable def booleanPivotRowsProgram :
    Program
      (BooleanPivotContext × List BooleanMatrixPosition)
      (List Bool)
      (prodBitEncoding booleanPivotContextEncoding
        (listBitEncoding booleanMatrixPositionEncoding))
      (listBitEncoding boolBitEncoding) :=
  retainedWordRow booleanPivotCellProgram

/-- The program computes the pivot-updated cells at all requested positions. -/
@[simp] theorem booleanPivotRowsProgram_run
    (context : BooleanPivotContext)
    (positions : List BooleanMatrixPosition) :
    booleanPivotRowsProgram.run (context, positions) =
      positions.map (booleanPivotCell context) := rfl

/-- The pivot cell list has one entry per requested position. -/
@[simp] theorem booleanPivotRowsProgram_length
    (context : BooleanPivotContext)
    (positions : List BooleanMatrixPosition) :
    (booleanPivotRowsProgram.run
      (context, positions)).length = positions.length := by
  simp

/-- A square matrix supplied in physical row-major order. -/
def booleanMatrixOfFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool) : BooleanMatrix :=
  List.ofFn (fun i => List.ofFn (matrix i))

/-- Reading entry `(i, j)` of the list matrix built from a function `Fin n → Fin n → Bool` returns
    that function's value at `(i, j)`. -/
theorem booleanMatrixGet_ofFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (i j : Fin n) :
    booleanMatrixGet (booleanMatrixOfFn matrix)
      (i.val, j.val) = matrix i j := by
  simp [booleanMatrixGet, booleanMatrixOfFn]

/-- On a physical square matrix, one pivot cell is exactly the
five-entry residual-pairing formula. -/
theorem booleanPivotCell_ofFn {n : ℕ}
    (matrix : Fin n → Fin n → Bool)
    (p q i j : Fin n) :
    booleanPivotCell
      ((p.val, q.val), booleanMatrixOfFn matrix)
      (i.val, j.val) =
    booleanPivotEntry
      (matrix i j) (matrix i q) (matrix p j)
      (matrix i p) (matrix q j) := by
  simp [booleanPivotCell, booleanMatrixGet_ofFn]

end SymPlGH.Complexity.Structured
