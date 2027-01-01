module

public import SymPlGH.Complexity.Structured.RationalColumnPivotSwapProgram
public import SymPlGH.Complexity.Structured.RationalNormalization

/-!
# Source-paid rational column pivot normalization

After a successful column search, the selected row is moved to the
start position and scaled by the inverse of its nonzero pivot cell.
If the scan returns the row-count sentinel, the matrix is unchanged.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalColumnPivotNormalizeProgram.Q := ratBitEncoding
open RationalColumnPivotNormalizeProgram
abbrev RationalColumnPivotNormalizeProgram.QL := listBitEncoding Q
abbrev RationalColumnPivotNormalizeProgram.QLL := listBitEncoding QL
abbrev RationalColumnPivotNormalizeProgram.N := natBitEncoding
abbrev RationalColumnPivotNormalizeProgram.Control := prodBitEncoding N N
abbrev RationalColumnPivotNormalizeProgram.Input := prodBitEncoding Control QLL
abbrev RationalColumnPivotNormalizeProgram.Output := prodBitEncoding N QLL

/-- Move the first nonzero suffix row to `start` and make its selected
column entry one. All scans and arithmetic use physical input words. -/
noncomputable def rationalColumnPivotNormalizeProgram :
    Program ((ℕ × ℕ) × List (List ℚ))
      (ℕ × List (List ℚ)) Input Output := by
  let control := projectFirst Control QLL
  let rows := projectSecond Control QLL
  let column := (projectFirst N N).comp control
  let start := (projectSecond N N).comp control
  let pivoted := rationalColumnPivotSwapProgram
  let pivot := (projectFirst N QLL).comp pivoted
  let swapped := (projectSecond N QLL).comp pivoted
  let rowCount := (lengthFramedList QL).comp rows
  let found := lessThan.comp (pivot.fanout rowCount)
  let startRow := (selectFramedListGetD QL []).comp
    (start.fanout swapped)
  let entry := (selectFramedListGetD Q 0).comp
    (column.fanout startRow)
  let inverse := rationalInverse.comp entry
  let scaled := rationalMatrixScaleRowProgram.comp
    ((inverse.fanout start).fanout swapped)
  let selected := (selectByBool QLL).comp
    (found.fanout (scaled.fanout rows))
  exact pivot.fanout selected

/-- The program moves the found pivot row to the start position and scales it by the inverse of its
    pivot entry. -/
@[simp] theorem rationalColumnPivotNormalizeProgram_run
    (column start : ℕ) (rows : List (List ℚ)) :
    rationalColumnPivotNormalizeProgram.run
        ((column, start), rows) =
      let pivot := rationalColumnPivotProgram.run
        ((column, start), rows)
      let swapped :=
        (rationalColumnPivotSwapProgram.run
          ((column, start), rows)).2
      (pivot,
        if pivot < rows.length then
          rationalMatrixScaleRowProgram.run
            (((rationalRowCoordinate
              (swapped[start]?.getD []) column)⁻¹,
              start), swapped)
        else rows) := by
  simp [rationalColumnPivotNormalizeProgram,
    rationalRowCoordinate]

/-- If the column search finds no pivot, normalization leaves the rows unchanged. -/
theorem rationalColumnPivotNormalizeProgram_sentinel
    (column start : ℕ) (rows : List (List ℚ))
    (hnone : rationalColumnPivotProgram.run
      ((column, start), rows) = rows.length) :
    (rationalColumnPivotNormalizeProgram.run
      ((column, start), rows)).2 = rows := by
  simp [rationalColumnPivotNormalizeProgram_run, hnone]

/-- Scaling a rational row scales each of its coordinates. -/
theorem rationalRowCoordinate_scale
    (scalar : ℚ) (row : List ℚ) (column : ℕ) :
    rationalRowCoordinate (row.map (scalar * ·)) column =
      scalar * rationalRowCoordinate row column := by
  simp only [rationalRowCoordinate, List.getElem?_map]
  cases h : row[column]? with
  | none => simp
  | some value => simp

end SymPlGH.Complexity.Structured
