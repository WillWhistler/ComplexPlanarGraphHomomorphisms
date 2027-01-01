module

public import SymPlGH.Bridge.Rational.RationalSelectedRowTranscriptHistoryStep
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistorySentinel
public import SymPlGH.Bridge.Rational.RationalSelectedRowTranscriptFields
public import SymPlGH.Bridge.Rational.RationalPivotTranscriptHistory
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptStep

/-!
# Source-minor history for both printed pivot transcripts

The physical machine prints pivot columns, current original-row
labels, and selected original rows. The history record identifies
these three lists with the corresponding fields of a nonzero source
minor after every column step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

theorem selectedColumns_ofFn_append
    {rank width : ℕ}
    (selected : Fin rank → Fin width) (column : Fin width) :
    List.ofFn (fun i : Fin (rank + 1) =>
      (rationalSelectOne selected column i).val) =
      List.ofFn (fun i : Fin rank => (selected i).val) ++
        [column.val] := by
  have hfun :
      (fun i : Fin (rank + 1) =>
        (rationalSelectOne selected column i).val) =
        Fin.append
          (fun i : Fin rank => (selected i).val)
          (fun _ : Fin 1 => column.val) := by
    funext i
    rw [rationalSelectOne_eq_append]
    refine Fin.addCases (fun earlier => ?_) (fun last => ?_) i
    · simp
    · fin_cases last
      simp
  rw [hfun, List.ofFn_fin_append]
  simp

/-- A paired physical transcript agrees with a selected-minor
history of the original source matrix. -/
structure RationalPairedPivotTranscriptHistory
    {m width : ℕ}
    (source : Matrix (Fin m) (Fin width) ℚ)
    (state : (((ℕ × List (List ℚ)) × List ℕ) ×
      (List ℕ × List ℕ))) where
  history : RationalPivotMinorHistory
    source state.1.1.1 state.1.1.2
  columns : state.1.2 =
    List.ofFn (fun i : Fin state.1.1.1 =>
      (history.pivotColumns i).val)
  labels : state.2.1 =
    List.ofFn (fun row : Fin m =>
      (history.rowLabel row).val)
  selected : state.2.2 =
    List.ofFn (fun i : Fin state.1.1.1 =>
      (history.pivotRows i).val)

set_option maxHeartbeats 5400000 in
/-- One in-range column preserves the exact correspondence between
all printed lists and the selected source minor. -/
noncomputable def RationalPairedPivotTranscriptHistory.step
    {m width rank : ℕ}
    {source : Matrix (Fin m) (Fin width) ℚ}
    {rows : List (List ℚ)}
    {pivots labels selected : List ℕ}
    (matched : RationalPairedPivotTranscriptHistory
      source (((rank, rows), pivots), (labels, selected)))
    (column : Fin width) :
    let output := (rationalPairedPivotTranscriptStep
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((((rank, rows), pivots), (labels, selected)),
          column.val)
    RationalPairedPivotTranscriptHistory source output := by
  let output := (rationalPairedPivotTranscriptStep
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent).run
      ((((rank, rows), pivots), (labels, selected)),
        column.val)
  change RationalPairedPivotTranscriptHistory source output
  by_cases hactive : rank < rows.length
  · let pass := (rationalMatrixPivotColumnProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((column.val, rank), rows)
    let start : Fin m :=
      ⟨rank, by rw [← matched.history.rowCount]; exact hactive⟩
    have hpassPivot : pass.1 =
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
          by rw [← matched.history.rowCount]; exact hfound⟩
      let next := matched.history.successfulColumn
        start rfl column pivot rfl
      have hcolumns : pivots ++ [column.val] =
          List.ofFn (fun i : Fin (rank + 1) =>
            (next.pivotColumns i).val) := by
        have hprinted : pivots = List.ofFn
            (fun i : Fin rank =>
              (matched.history.pivotColumns i).val) :=
          matched.columns
        rw [hprinted]
        change List.ofFn
          (fun i : Fin rank =>
            (matched.history.pivotColumns i).val) ++
            [column.val] =
          List.ofFn (fun i : Fin (rank + 1) =>
            (next.pivotColumns i).val)
        rw [show next.pivotColumns =
            rationalSelectOne matched.history.pivotColumns
              column from
          matched.history.successfulColumn_pivotColumns
            start rfl column pivot rfl]
        exact (selectedColumns_ofFn_append
          matched.history.pivotColumns column).symm
      have hrows :=
        rationalSelectedRowTranscriptStep_success_fields
          matched.history start pivot rfl column rfl
          labels selected matched.labels matched.selected
      have hcolumnOutput :
          (rationalMatrixPivotTranscriptStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              (((rank, rows), pivots), column.val) =
          ((rank + 1, pass.2), pivots ++ [column.val]) := by
        rw [rationalMatrixPivotTranscriptStepProgram_run,
          rationalMatrixPivotColumnStepProgram_run]
        have hfoundPass : pass.1 < rows.length := by
          rw [hpassPivot]
          exact hfound
        change
          ((if rank < rows.length then
              (if pass.1 < rows.length then rank + 1 else rank,
                pass.2)
            else (rank, rows)),
            if rank < (if rank < rows.length then
                (if pass.1 < rows.length then rank + 1 else rank,
                  pass.2)
              else (rank, rows)).1 then
              pivots ++ [column.val] else pivots) = _
        simp [hactive, hfoundPass]
      have houtput : output =
          (((rank + 1, pass.2), pivots ++ [column.val]),
           (List.ofFn fun row : Fin m =>
              (matched.history.rowLabel
                (Equiv.swap pivot start row)).val,
            List.ofFn fun i : Fin (rank + 1) =>
              (rationalSelectOne matched.history.pivotRows
                (matched.history.rowLabel pivot) i).val)) := by
        calc
          output =
              ((rationalMatrixPivotTranscriptStepProgram
                rationalHistoryColumnCapConstant
                rationalHistoryColumnCapExponent).run
                  (((rank, rows), pivots), column.val),
               rationalSelectedRowTranscriptStep.run
                  (((rank, rows), (labels, selected)),
                    column.val)) :=
            rationalPairedPivotTranscriptStep_run
              rationalHistoryColumnCapConstant
              rationalHistoryColumnCapExponent rank column.val
              rows pivots labels selected
          _ = _ := by rw [hcolumnOutput, hrows]
      rw [houtput]
      refine ⟨next, hcolumns, ?_, ?_⟩
      · rw [show next.rowLabel =
          (Equiv.swap pivot start).trans matched.history.rowLabel
            from matched.history.successfulColumn_rowLabel
              start rfl column pivot rfl]
        rfl
      · rw [show next.pivotRows =
          rationalSelectOne matched.history.pivotRows
            (matched.history.rowLabel pivot) from
          matched.history.successfulColumn_pivotRows
            start rfl column pivot rfl]
    · have hscanLe : rationalColumnPivotProgram.run
          ((column.val, rank), rows) ≤ rows.length :=
        rationalColumnPivotProgram_le_rowCount
          column.val rank rows (Nat.le_of_lt hactive)
      have hnone : rationalColumnPivotProgram.run
          ((column.val, rank), rows) = rows.length := by
        omega
      let next := matched.history.sentinelColumn
        start column hnone
      have hcolumns : pivots =
          List.ofFn (fun i : Fin rank =>
            (next.pivotColumns i).val) := by
        have hprinted : pivots = List.ofFn
            (fun i : Fin rank =>
              (matched.history.pivotColumns i).val) :=
          matched.columns
        rw [hprinted]
        rw [show next.pivotColumns =
            matched.history.pivotColumns from
          matched.history.sentinelColumn_pivotColumns
            start column hnone]
      have hrows :
          rationalSelectedRowTranscriptStep.run
            (((rank, rows), (labels, selected)),
              column.val) = (labels, selected) := by
        rw [rationalSelectedRowTranscriptStep_run]
        simp [hactive, hnone]
      have hcolumnOutput :
          (rationalMatrixPivotTranscriptStepProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              (((rank, rows), pivots), column.val) =
          ((rank, pass.2), pivots) := by
        rw [rationalMatrixPivotTranscriptStepProgram_run,
          rationalMatrixPivotColumnStepProgram_run]
        have hnonePass : ¬ pass.1 < rows.length := by
          rw [hpassPivot]
          exact hfound
        change
          ((if rank < rows.length then
              (if pass.1 < rows.length then rank + 1 else rank,
                pass.2)
            else (rank, rows)),
            if rank < (if rank < rows.length then
                (if pass.1 < rows.length then rank + 1 else rank,
                  pass.2)
              else (rank, rows)).1 then
              pivots ++ [column.val] else pivots) = _
        simp [hactive, hnonePass]
      have houtput : output =
          (((rank, pass.2), pivots),
           (labels, selected)) := by
        calc
          output =
              ((rationalMatrixPivotTranscriptStepProgram
                rationalHistoryColumnCapConstant
                rationalHistoryColumnCapExponent).run
                  (((rank, rows), pivots), column.val),
               rationalSelectedRowTranscriptStep.run
                  (((rank, rows), (labels, selected)),
                    column.val)) :=
            rationalPairedPivotTranscriptStep_run
              rationalHistoryColumnCapConstant
              rationalHistoryColumnCapExponent rank column.val
              rows pivots labels selected
          _ = _ := by rw [hcolumnOutput, hrows]
      rw [houtput]
      refine ⟨next, hcolumns, ?_, ?_⟩
      · rw [matched.labels,
          matched.history.sentinelColumn_rowLabel
            start column hnone]
      · rw [matched.selected,
          matched.history.sentinelColumn_pivotRows
            start column hnone]
  · have houtput : output =
        (((rank, rows), pivots), (labels, selected)) := by
      dsimp only [output]
      rw [rationalPairedPivotTranscriptStep_run,
        rationalMatrixPivotTranscriptStepProgram_run,
        rationalMatrixPivotColumnStepProgram_run,
        rationalSelectedRowTranscriptStep_run]
      simp [hactive]
    rw [houtput]
    exact matched

end SymPlGH.Bridge
