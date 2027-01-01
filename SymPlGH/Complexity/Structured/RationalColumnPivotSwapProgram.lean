module

public import SymPlGH.Complexity.Structured.RationalColumnPivotSound
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid rational column pivot swap

The row-count sentinel leaves the physical matrix alone. A found
column pivot swaps the selected row into the supplied start position.
The search, comparison, row selection and swap are standard TM2
programs on the same framed matrix.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalColumnPivotSwapProgram.QL := listBitEncoding ratBitEncoding
open RationalColumnPivotSwapProgram
abbrev RationalColumnPivotSwapProgram.QLL := listBitEncoding QL
abbrev RationalColumnPivotSwapProgram.N := natBitEncoding
abbrev RationalColumnPivotSwapProgram.Control := prodBitEncoding N N
abbrev RationalColumnPivotSwapProgram.Input := prodBitEncoding Control QLL
abbrev RationalColumnPivotSwapProgram.Output := prodBitEncoding N QLL

/-- Search one physical column and bring the first nonzero suffix row
to `start`. The output retains the numeric pivot, including the
row-count sentinel. -/
noncomputable def rationalColumnPivotSwapProgram :
    Program ((ℕ × ℕ) × List (List ℚ))
      (ℕ × List (List ℚ)) Input Output := by
  let control := projectFirst Control QLL
  let rows := projectSecond Control QLL
  let start := (projectSecond N N).comp control
  let pivot := rationalColumnPivotProgram
  let rowCount := (lengthFramedList QL).comp rows
  let found := lessThan.comp (pivot.fanout rowCount)
  let swapped := rationalMatrixSwapRowsProgram.comp
    ((pivot.fanout start).fanout rows)
  let selected := (selectByBool QLL).comp
    (found.fanout (swapped.fanout rows))
  exact pivot.fanout selected

/-- The program searches the column for a pivot and, if one is found, swaps its row into the start
    position. -/
@[simp] theorem rationalColumnPivotSwapProgram_run
    (column start : ℕ) (rows : List (List ℚ)) :
    rationalColumnPivotSwapProgram.run
        ((column, start), rows) =
      let pivot := rationalColumnPivotProgram.run
        ((column, start), rows)
      (pivot,
        if pivot < rows.length then
          rationalMatrixSwapRowsProgram.run
            ((pivot, start), rows)
        else rows) := by
  simp [rationalColumnPivotSwapProgram]

private theorem rationalMatrixSwapRowsProgram_start
    (pivot start : ℕ) (rows : List (List ℚ))
    (hstart : start < rows.length) :
    (rationalMatrixSwapRowsProgram.run
      ((pivot, start), rows))[start]?.getD [] =
        rows[pivot]?.getD [] := by
  rw [rationalMatrixSwapRowsProgram_run,
    List.getElem?_mapIdx]
  rw [List.getElem?_eq_getElem hstart]
  by_cases h : start = pivot
  · subst pivot
    simp [List.getElem?_eq_getElem hstart]
  · simp [h]

/-- A successful source-paid swap puts a nonzero entry of the selected
column in the start row. -/
theorem rationalColumnPivotSwapProgram_start_nonzero
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start < rows.length)
    (hfound : rationalColumnPivotProgram.run
      ((column, start), rows) < rows.length) :
    rationalRowCoordinate
      ((rationalColumnPivotSwapProgram.run
        ((column, start), rows)).2[start]?.getD []) column ≠ 0 := by
  let pivot := rationalColumnPivotProgram.run
    ((column, start), rows)
  have hpivot : pivot < rows.length := hfound
  have hcell := rationalColumnPivotProgram_cell_nonzero
    column start rows (Nat.le_of_lt hstart) hfound
  rw [rationalColumnPivotSwapProgram_run]
  simp only [ite_eq_left hfound]
  rw [
    rationalMatrixSwapRowsProgram_start pivot start rows hstart]
  exact hcell

end SymPlGH.Complexity.Structured
