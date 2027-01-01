module

public import SymPlGH.Complexity.Structured.RationalColumnPivotProgram

/-!
# Physical column pivot soundness

The index returned below the row-count sentinel addresses a genuine
nonzero entry of the original framed matrix. This converts the
suffix-level search theorem into the cell-level fact used by a
Gaussian pivot step.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

private theorem rationalRowCoordinate_drop
    (values : List ℚ) (start index : ℕ)
    (hindex : start + index < values.length) :
    rationalRowCoordinate (values.drop start) index =
      rationalRowCoordinate values (start + index) := by
  simp [rationalRowCoordinate, hindex]

/-- A pivot index returned below the row count addresses a nonzero entry of the column. -/
theorem rationalColumnPivotProgram_cell_nonzero
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start ≤ rows.length)
    (hfound : rationalColumnPivotProgram.run
      ((column, start), rows) < rows.length) :
    rationalRowCoordinate
      (rows[rationalColumnPivotProgram.run
        ((column, start), rows)]?.getD []) column ≠ 0 := by
  let values := rows.map fun row =>
    rationalRowCoordinate row column
  let pivot := rationalColumnPivotProgram.run
    ((column, start), rows)
  have hpivot : start ≤ pivot := by
    simp [pivot, rationalColumnPivotProgram_run]
  have hposition : start + (pivot - start) = pivot := by omega
  have hbound : start + (pivot - start) < values.length := by
    have hpivot' : pivot < rows.length := hfound
    simpa [values, hposition] using hpivot'
  have hdrop := rationalColumnPivotProgram_found_nonzero
    column start rows hstart hfound
  have hvalue : rationalRowCoordinate values pivot ≠ 0 := by
    rw [← hposition]
    rw [← rationalRowCoordinate_drop values start
      (pivot - start) hbound]
    simpa [values, pivot, rationalRowCoordinate] using hdrop
  have hget :
      rationalRowCoordinate values pivot =
        rationalRowCoordinate (rows[pivot]?.getD []) column := by
    have hpivot' : pivot < rows.length := hfound
    simp [values, rationalRowCoordinate,
      List.getElem?_eq_getElem hpivot']
  exact hget ▸ hvalue

end SymPlGH.Complexity.Structured
