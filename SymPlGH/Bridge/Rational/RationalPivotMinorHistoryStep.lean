module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistorySentinel
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnStepProgram

/-!
# One rank-carrying physical Gaussian column step

For a rectangular source history, the actual rank-carrying program
preserves the pivot-minor invariant in both branches. A successful
scan extends the selected prefix; a sentinel scan preserves it.
This is the step used by the outer source-paid Gaussian column fold.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The pivot returned by the column program is the result of the column scan. -/
theorem rationalMatrixPivotColumnProgram_pivot_eq_scan
    (constant exponent column start : ℕ)
    (rows : List (List ℚ)) :
    ((rationalMatrixPivotColumnProgram
      constant exponent).run ((column, start), rows)).1 =
        rationalColumnPivotProgram.run
          ((column, start), rows) := by
  rw [rationalMatrixPivotColumnProgram_run,
    rationalColumnPivotNormalizeProgram_run]

/-- The history after one Gaussian column step. -/
noncomputable def RationalPivotMinorHistory.columnStep
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (column : Fin w) :
    let output :=
      (rationalMatrixPivotColumnStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((rank, rows), column.val)
    RationalPivotMinorHistory source output.1 output.2 := by
  dsimp only
  rw [rationalMatrixPivotColumnStepProgram_run]
  by_cases hactive : rank < rows.length
  · simp only [ite_eq_left hactive]
    let start : Fin m :=
      ⟨rank, by rw [← history.rowCount]; exact hactive⟩
    have hpassPivot :
        ((rationalMatrixPivotColumnProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((column.val, rank), rows)).1 =
        rationalColumnPivotProgram.run
          ((column.val, rank), rows) :=
      rationalMatrixPivotColumnProgram_pivot_eq_scan
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent
        column.val rank rows
    by_cases hfound : rationalColumnPivotProgram.run
        ((column.val, rank), rows) < rows.length
    · let pivot : Fin m :=
        ⟨rationalColumnPivotProgram.run
          ((column.val, rank), rows),
          by rw [← history.rowCount]; exact hfound⟩
      have hsuccess := history.successfulColumn
        start rfl column pivot rfl
      simpa only [hpassPivot, ite_eq_left hfound] using hsuccess
    · have hscanLe : rationalColumnPivotProgram.run
          ((column.val, rank), rows) ≤ rows.length :=
        rationalColumnPivotProgram_le_rowCount
          column.val rank rows (Nat.le_of_lt hactive)
      have hnone : rationalColumnPivotProgram.run
          ((column.val, rank), rows) = rows.length := by
        omega
      have hsent := history.sentinelColumn
        start column hnone
      simpa only [hpassPivot, ite_eq_right hfound] using hsent
  · simp only [ite_eq_right hactive]
    exact history

/-- Every outer prefix of in-range columns carries a genuine
pivot-minor history through the actual rank-carrying physical fold. -/
noncomputable def RationalPivotMinorHistory.columnFold
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < w) :
    let output :=
      foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        ((rank, rows), columns)
    RationalPivotMinorHistory source output.1 output.2 := by
  induction columns generalizing rank rows with
  | nil =>
      exact history
  | cons column rest ih =>
      let col : Fin w :=
        ⟨column, hcolumns column (by simp)⟩
      let next :=
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((rank, rows), column)
      have hnext : RationalPivotMinorHistory
          source next.1 next.2 :=
        history.columnStep col
      have hrest : ∀ c ∈ rest, c < w := by
        intro c hc
        exact hcolumns c (by simp [hc])
      change RationalPivotMinorHistory source
        (foldWords
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          (next, rest)).1
        (foldWords
          (rationalMatrixPivotColumnStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
          (next, rest)).2
      exact ih hnext hrest

/-- The physical rank counter remains at most the fixed row count
through every outer column prefix. This uses the rank-carrying step
theorem, independently of determinant nonzeroness. -/
theorem RationalPivotMinorHistory.columnFold_rank_le
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (hrank : rank ≤ m)
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < w) :
    (foldWords
      (rationalMatrixPivotColumnStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
      ((rank, rows), columns)).1 ≤ m := by
  induction columns generalizing rank rows with
  | nil => exact hrank
  | cons column rest ih =>
      let col : Fin w :=
        ⟨column, hcolumns column (by simp)⟩
      let next :=
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((rank, rows), column)
      have hnextHistory : RationalPivotMinorHistory
          source next.1 next.2 := history.columnStep col
      have hnextRank : next.1 ≤ m := by
        have hstep := rationalMatrixPivotColumnStepProgram_rank_le
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent
          rank column rows
          (by rw [history.rowCount]; exact hrank)
        simpa only [history.rowCount] using hstep
      have hrest : ∀ c ∈ rest, c < w := by
        intro c hc
        exact hcolumns c (by simp [hc])
      change (foldWords
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
        (next, rest)).1 ≤ m
      exact ih hnextHistory hnextRank hrest

end SymPlGH.Bridge
