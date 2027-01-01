module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryStep

/-!
# Coefficient-column provenance of physical pivot minors

The selected source minor of a physical Gaussian history uses only
columns already visited by the ordered coefficient schedule. This
records the condition separately from the general augmented-matrix
history, whose selected columns may include the right-hand side.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- A selected-column prefix can be extended by the next scheduled
column without leaving the enlarged prefix. -/
theorem rationalSelectOne_columns_lt_succ
    {rank width cutoff : ℕ}
    (columns : Fin rank → Fin width)
    (hcolumns : ∀ index, (columns index).val < cutoff)
    (column : Fin width) (hcolumn : column.val = cutoff) :
    ∀ index : Fin (rank + 1),
      (rationalSelectOne columns column index).val < cutoff + 1 := by
  intro index
  rw [rationalSelectOne_eq_append]
  refine Fin.addCases (fun earlier => ?_) (fun last => ?_) index
  · simpa only [Fin.append_left] using
      Nat.lt_succ_of_lt (hcolumns earlier)
  · fin_cases last
    simpa only [Fin.append_right, hcolumn] using
      Nat.lt_succ_self cutoff

/-- A physical minor history with every selected source column in a
known numeric prefix. -/
structure RationalPivotMinorColumnBound
    {m width : ℕ}
    (source : Matrix (Fin m) (Fin width) ℚ)
    (rank cutoff : ℕ) (rows : List (List ℚ)) where
  history : RationalPivotMinorHistory source rank rows
  selected : ∀ index, (history.pivotColumns index).val < cutoff

namespace RationalPivotMinorColumnBound

variable {m width rank cutoff : ℕ}
variable {source : Matrix (Fin m) (Fin width) ℚ}
variable {rows : List (List ℚ)}

set_option maxHeartbeats 800000 in
/-- The complete fixed-capacity physical column step retains an
augmented-source minor supported on the processed coefficient prefix. -/
noncomputable def step
    (bound : RationalPivotMinorColumnBound source rank cutoff rows)
    (column : Fin width) (hcolumn : column.val = cutoff) :
    let output :=
      (rationalMatrixPivotColumnStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((rank, rows), column.val)
    RationalPivotMinorColumnBound source output.1
      (cutoff + 1) output.2 := by
  dsimp only
  rw [rationalMatrixPivotColumnStepProgram_run]
  by_cases hactive : rank < rows.length
  · simp only [ite_eq_left hactive]
    let start : Fin m :=
      ⟨rank, by rw [← bound.history.rowCount]; exact hactive⟩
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
          by rw [← bound.history.rowCount]; exact hfound⟩
      let next := bound.history.successfulColumn
        start rfl column pivot rfl
      have hnext : RationalPivotMinorColumnBound source
          (rank + 1) (cutoff + 1)
          (((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, rank), rows)).2) := by
        refine ⟨next, ?_⟩
        rw [bound.history.successfulColumn_pivotColumns
          start rfl column pivot rfl]
        exact rationalSelectOne_columns_lt_succ
          bound.history.pivotColumns bound.selected
          column hcolumn
      simpa only [hpassPivot, ite_eq_left hfound] using hnext
    · have hscanLe : rationalColumnPivotProgram.run
          ((column.val, rank), rows) ≤ rows.length :=
        rationalColumnPivotProgram_le_rowCount
          column.val rank rows (Nat.le_of_lt hactive)
      have hnone : rationalColumnPivotProgram.run
          ((column.val, rank), rows) = rows.length := by
        omega
      let next := bound.history.sentinelColumn
        start column hnone
      have hnext : RationalPivotMinorColumnBound source rank
          (cutoff + 1)
          (((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((column.val, rank), rows)).2) := by
        refine ⟨next, ?_⟩
        rw [bound.history.sentinelColumn_pivotColumns
          start column hnone]
        intro index
        exact Nat.lt_succ_of_lt (bound.selected index)
      simpa only [hpassPivot, ite_eq_right hfound] using hnext
  · simp only [ite_eq_right hactive]
    refine ⟨bound.history, ?_⟩
    intro index
    exact Nat.lt_succ_of_lt (bound.selected index)

end RationalPivotMinorColumnBound

end SymPlGH.Bridge
