module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryStep
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryColumnInactive

/-!
# Inactive-row heights through the physical Gaussian column fold

The selected-minor invariant bounds active entries of the original
augmented source. A successful scan normalizes exactly one new row;
a sentinel scan preserves the matrix. This file carries the resulting
uniform inactive-row envelope through the rank-carrying column fold.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A column step keeps the inactive entries within the bound. -/
theorem RationalPivotMinorHistory.columnStep_inactiveBound
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (column : Fin (n + 1))
    (hold : history.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3)) :
    (history.columnStep column).InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3) := by
  dsimp only [RationalPivotMinorHistory.InactiveBound]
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
      have hbound := history.successfulColumn_inactiveBound
        A b start rfl column pivot rfl hold
      simpa only [hpassPivot, ite_eq_left hfound] using hbound
    · have hscanLe : rationalColumnPivotProgram.run
          ((column.val, rank), rows) ≤ rows.length :=
        rationalColumnPivotProgram_le_rowCount
          column.val rank rows (Nat.le_of_lt hactive)
      have hnone : rationalColumnPivotProgram.run
          ((column.val, rank), rows) = rows.length := by
        omega
      have hnoop := history.sentinelColumn_output
        start column hnone
      intro row hrow readColumn
      have hrow' : row.val < rank := by
        simpa only [hpassPivot, ite_eq_right hfound] using hrow
      have hnoop' :
          ((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, rank), rows)).2 = rows := hnoop
      rw [hnoop']
      exact hold row hrow' readColumn
  · simp only [ite_eq_right hactive]
    exact hold

/-- Every complete outer prefix preserves the fixed inactive-row
envelope of its original augmented source. -/
theorem RationalPivotMinorHistory.columnFold_inactiveBound
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (hold : history.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3))
    (columns : List ℕ)
    (hcolumns : ∀ column ∈ columns, column < n + 1) :
    (history.columnFold columns hcolumns).InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun sourceRow : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
          1) ^ 2) + 3) := by
  induction columns generalizing rank rows with
  | nil => exact hold
  | cons column rest ih =>
      let col : Fin (n + 1) :=
        ⟨column, hcolumns column (by simp)⟩
      let next :=
        (rationalMatrixPivotColumnStepProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((rank, rows), column)
      have hnextHistory : RationalPivotMinorHistory
          (rationalAugmentedMatrix A b) next.1 next.2 :=
        history.columnStep col
      have hnextBound : hnextHistory.InactiveBound
          (6 * (512 *
            ((listBitEncoding
              (listBitEncoding ratBitEncoding)).size
                (List.ofFn fun sourceRow : Fin m =>
                  List.ofFn (rationalAugmentedMatrix A b sourceRow)) +
              1) ^ 2) + 3) :=
        history.columnStep_inactiveBound A b col hold
      have hrest : ∀ c ∈ rest, c < n + 1 := by
        intro c hc
        exact hcolumns c (by simp [hc])
      change (hnextHistory.columnFold rest hrest).InactiveBound _
      exact ih hnextHistory hnextBound hrest

end SymPlGH.Bridge
