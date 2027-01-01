module

public import SymPlGH.Bridge.Rational.RationalEliminationFoldCoordinates
public import SymPlGH.Complexity.Structured.RationalMatrixMemberSize
public import SymPlGH.Complexity.Structured.RationalDivisionSize
/-!
# Row lengths in physical Gaussian elimination

Scaling and row addition change coordinate values but retain the
ordered row shapes. This permits a coordinate bit bound to be lifted
to the whole framed matrix word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Scaling a row keeps its length. -/
theorem rationalMatrixScaleRowProgram_rowLength
    (scalar : ℚ) (source row : ℕ)
    (rows : List (List ℚ))
    (hrow : row < rows.length) :
    ((rationalMatrixScaleRowProgram.run
      ((scalar, source), rows))[row]?.getD []).length =
        (rows[row]?.getD []).length := by
  rw [rationalMatrixScaleRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hrow]
  split <;> simp

/-- Eliminating a column keeps the row lengths. -/
theorem rationalColumnEliminateRowProgram_rowLength
    (column source target row : ℕ)
    (rows : List (List ℚ))
    (hrow : row < rows.length) :
    ((rationalColumnEliminateRowProgram.run
      (((column, source), target), rows))[row]?.getD []).length =
      (rows[row]?.getD []).length := by
  rw [rationalColumnEliminateRowProgram_run,
    rationalMatrixAddRowProgram_run,
    List.getElem?_mapIdx,
    List.getElem?_eq_getElem hrow]
  split
  · simp [rationalListAxpyProgram_run]
  · simp

/-- The elimination fold keeps the row lengths. -/
theorem rationalMatrixEliminationFold_rowLength
    (column source row : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hrow : row < rows.length) :
    (((foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).2)[row]?.getD []).length =
      (rows[row]?.getD []).length := by
  induction targets generalizing rows with
  | nil => rfl
  | cons target rest ih =>
      let edited := rationalColumnEliminateRowProgram.run
        (((column, source), target), rows)
      have hbound : row < edited.length := by
        rw [rationalColumnEliminateRowProgram_length]
        exact hrow
      change (((foldWords
        rationalMatrixEliminationStepProgram.run
          (((column, source), edited), rest)).2)[row]?.getD []).length =
            (rows[row]?.getD []).length
      rw [ih edited hbound]
      exact rationalColumnEliminateRowProgram_rowLength
        column source target row rows hrow

/-- The elimination fold keeps the row lengths. -/
theorem rationalNormalizedEliminationFold_rowLength
    (column source row : ℕ)
    (rows : List (List ℚ)) (targets : List ℕ)
    (hrow : row < rows.length) :
    let a := rationalRowCoordinate
      (rows[source]?.getD []) column
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, source), rows)
    let finalRows :=
      (foldWords rationalMatrixEliminationStepProgram.run
        (((column, source), scaled), targets)).2
    (finalRows[row]?.getD []).length =
      (rows[row]?.getD []).length := by
  dsimp only
  let a := rationalRowCoordinate
    (rows[source]?.getD []) column
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, source), rows)
  have hscaled : row < scaled.length := by
    rw [rationalMatrixScaleRowProgram_length]
    exact hrow
  exact (rationalMatrixEliminationFold_rowLength
      column source row scaled targets hscaled).trans
    (rationalMatrixScaleRowProgram_rowLength
      a⁻¹ source row rows hrow)

end SymPlGH.Bridge
