module

public import SymPlGH.Bridge.Rational.RationalPivotTranscriptSourceExact
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryStep

/-!
# Printed pivot columns and the physical selected-minor history

The transcript is paired with a pivot-minor history by an explicit
equality of finite lists. This is the bridge from source-paid printed
columns to the selected source minor used by the Gaussian proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


theorem rationalPivotColumns_ofFn_append
    {rank width : ℕ}
    (columns : Fin rank → Fin width)
    (column : Fin width) :
    List.ofFn (fun i : Fin (rank + 1) =>
      (rationalSelectOne columns column i).val) =
      List.ofFn (fun i : Fin rank => (columns i).val) ++
        [column.val] := by
  have hfun :
      (fun i : Fin (rank + 1) =>
        (rationalSelectOne columns column i).val) =
        Fin.append
          (fun i : Fin rank => (columns i).val)
          (fun _ : Fin 1 => column.val) := by
    funext i
    rw [rationalSelectOne_eq_append]
    refine Fin.addCases (fun earlier => ?_) (fun last => ?_) i
    · simp
    · fin_cases last
      simp
  rw [hfun, List.ofFn_fin_append]
  simp

/-- A physical Gaussian state and printed pivot list match a
selected-minor history of their original source matrix. -/
structure RationalPivotTranscriptHistory
    {m width : ℕ}
    (source : Matrix (Fin m) (Fin width) ℚ)
    (state : (ℕ × List (List ℚ)) × List ℕ) where
  history : RationalPivotMinorHistory
    source state.1.1 state.1.2
  printed : state.2 =
    List.ofFn (fun i : Fin state.1.1 =>
      (history.pivotColumns i).val)

set_option maxHeartbeats 2200000 in
/-- One physical column step preserves equality between the printed
list and the source-minor history's selected columns. The proof
handles a successful scan, a sentinel scan and an inactive rank. -/
noncomputable def RationalPivotTranscriptHistory.step
    {m width rank : ℕ}
    {source : Matrix (Fin m) (Fin width) ℚ}
    {rows : List (List ℚ)} {pivots : List ℕ}
    (matched : RationalPivotTranscriptHistory
      source ((rank, rows), pivots))
    (column : Fin width) :
    let output :=
      (rationalMatrixPivotTranscriptStepProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          (((rank, rows), pivots), column.val)
    RationalPivotTranscriptHistory source output := by
  let output := (rationalMatrixPivotTranscriptStepProgram
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent).run
      (((rank, rows), pivots), column.val)
  change RationalPivotTranscriptHistory source output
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
      have hprinted : pivots ++ [column.val] =
          List.ofFn (fun i : Fin (rank + 1) =>
            (next.pivotColumns i).val) := by
        have hmatched : pivots =
            List.ofFn (fun i : Fin rank =>
              (matched.history.pivotColumns i).val) :=
          matched.printed
        have hnew : next.pivotColumns =
            rationalSelectOne matched.history.pivotColumns
              column :=
          matched.history.successfulColumn_pivotColumns
            start rfl column pivot rfl
        rw [hmatched, hnew]
        exact (rationalPivotColumns_ofFn_append
          matched.history.pivotColumns column).symm
      have hresult : RationalPivotTranscriptHistory source
          ((rank + 1, pass.2), pivots ++ [column.val]) :=
        ⟨next, hprinted⟩
      have houtput : output =
          ((rank + 1, pass.2), pivots ++ [column.val]) := by
        dsimp only [output]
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
      rw [houtput]
      exact hresult
    · have hscanLe : rationalColumnPivotProgram.run
          ((column.val, rank), rows) ≤ rows.length :=
        rationalColumnPivotProgram_le_rowCount
          column.val rank rows (Nat.le_of_lt hactive)
      have hnone : rationalColumnPivotProgram.run
          ((column.val, rank), rows) = rows.length := by
        omega
      let next := matched.history.sentinelColumn
        start column hnone
      have hprinted : pivots =
          List.ofFn (fun i : Fin rank =>
            (next.pivotColumns i).val) := by
        have hmatched : pivots =
            List.ofFn (fun i : Fin rank =>
              (matched.history.pivotColumns i).val) :=
          matched.printed
        have hnew : next.pivotColumns =
            matched.history.pivotColumns :=
          matched.history.sentinelColumn_pivotColumns
            start column hnone
        rw [hmatched, hnew]
      have hresult : RationalPivotTranscriptHistory source
          ((rank, pass.2), pivots) :=
        ⟨next, hprinted⟩
      have houtput : output = ((rank, pass.2), pivots) := by
        dsimp only [output]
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
      rw [houtput]
      exact hresult
  · have houtput : output = ((rank, rows), pivots) := by
      dsimp only [output]
      rw [rationalMatrixPivotTranscriptStepProgram_run,
        rationalMatrixPivotColumnStepProgram_run]
      simp only [ite_eq_right hactive, lt_irrefl, ite_false]
    rw [houtput]
    exact matched

end SymPlGH.Bridge
