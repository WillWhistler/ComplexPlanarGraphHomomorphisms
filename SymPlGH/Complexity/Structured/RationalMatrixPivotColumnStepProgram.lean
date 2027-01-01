module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One rank-carrying rational Gaussian column step

The state stores the next pivot-row index and the complete framed
augmented matrix. If that row is already past the matrix, the step
returns the state unchanged. Otherwise it runs the source-capped
pivot-column program and advances the rank exactly when a pivot is
found. The column index is a binary input to the step.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixPivotColumnStepProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixPivotColumnStepProgram
abbrev RationalMatrixPivotColumnStepProgram.QLL := listBitEncoding QL
abbrev RationalMatrixPivotColumnStepProgram.N := natBitEncoding
abbrev RationalMatrixPivotColumnStepProgram.State := prodBitEncoding N QLL
abbrev RationalMatrixPivotColumnStepProgram.Input := prodBitEncoding State N

/-- The polynomial-time program sending `((rank, rows), column)` to the result of one Gaussian
    column pass at row `rank`: the rank goes up by one when a pivot is found, and the input is
    returned unchanged when `rank` is at least the number of rows. -/
noncomputable def rationalMatrixPivotColumnStepProgram
    (capConstant exponent : ℕ) :
    Program ((ℕ × List (List ℚ)) × ℕ)
      (ℕ × List (List ℚ)) Input State := by
  let state := projectFirst State N
  let column := projectSecond State N
  let rank := (projectFirst N QLL).comp state
  let rows := (projectSecond N QLL).comp state
  let rowCount := (lengthFramedList QL).comp rows
  let active := lessThan.comp (rank.fanout rowCount)
  let pass := (rationalMatrixPivotColumnProgram
    capConstant exponent).comp
      ((column.fanout rank).fanout rows)
  let pivot := (projectFirst N QLL).comp pass
  let outputRows := (projectSecond N QLL).comp pass
  let found := lessThan.comp (pivot.fanout rowCount)
  let nextRank := add.comp
    (rank.fanout (constant Input N 1))
  let outputRank := (selectByBool N).comp
    (found.fanout (nextRank.fanout rank))
  let updated := outputRank.fanout outputRows
  exact (selectByBool State).comp
    (active.fanout (updated.fanout state))

/-- One Gaussian column step performs a pivot pass at the current rank when the rank is below the
    row count, and increases the rank when a pivot is found. -/
@[simp] theorem rationalMatrixPivotColumnStepProgram_run
    (capConstant exponent rank column : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixPivotColumnStepProgram capConstant exponent).run
        ((rank, rows), column) =
      if rank < rows.length then
        let pass := (rationalMatrixPivotColumnProgram
          capConstant exponent).run ((column, rank), rows)
        (if pass.1 < rows.length then rank + 1 else rank,
          pass.2)
      else (rank, rows) := by
  simp [rationalMatrixPivotColumnStepProgram]

/-- A Gaussian column step keeps the rank at most the row count. -/
theorem rationalMatrixPivotColumnStepProgram_rank_le
    (capConstant exponent rank column : ℕ)
    (rows : List (List ℚ))
    (hrank : rank ≤ rows.length) :
    ((rationalMatrixPivotColumnStepProgram
      capConstant exponent).run ((rank, rows), column)).1 ≤
      rows.length := by
  rw [rationalMatrixPivotColumnStepProgram_run]
  by_cases hactive : rank < rows.length
  · simp only [ite_eq_left hactive]
    split_ifs <;> omega
  · simpa only [ite_eq_right hactive] using hrank

end SymPlGH.Complexity.Structured
