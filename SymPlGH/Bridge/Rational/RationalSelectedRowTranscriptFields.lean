module

public import SymPlGH.Bridge.Rational.RationalSelectedRowLabelSwap
public import SymPlGH.Complexity.Structured.RationalSelectedRowTranscriptStep

/-!
# Physical selected-row output in history fields

This equation mentions only the old row labels and selected rows.
The source-paid Gaussian history constructor is kept out of the
program equality; its field equations are applied afterward.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

private theorem selectedRows_ofFn_append
    {rank m : ℕ}
    (selected : Fin rank → Fin m) (row : Fin m) :
    List.ofFn (fun i : Fin (rank + 1) =>
      (rationalSelectOne selected row i).val) =
      List.ofFn (fun i : Fin rank => (selected i).val) ++
        [row.val] := by
  have hfun :
      (fun i : Fin (rank + 1) =>
        (rationalSelectOne selected row i).val) =
        Fin.append
          (fun i : Fin rank => (selected i).val)
          (fun _ : Fin 1 => row.val) := by
    funext i
    rw [rationalSelectOne_eq_append]
    refine Fin.addCases (fun earlier => ?_) (fun last => ?_) i
    · simp
    · fin_cases last
      simp
  rw [hfun, List.ofFn_fin_append]
  simp

/-- A successful scan prints the transposed row labels and appends
the original source row chosen at the physical pivot position. -/
theorem rationalSelectedRowTranscriptStep_success_fields
    {m width rank : ℕ}
    {source : Matrix (Fin m) (Fin width) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start pivot : Fin m)
    (hstart : start.val = rank)
    (column : Fin width)
    (hchosen : rationalColumnPivotProgram.run
      ((column.val, rank), rows) = pivot.val)
    (labels selected : List ℕ)
    (hlabels : labels = List.ofFn fun row : Fin m =>
      (history.rowLabel row).val)
    (hselected : selected = List.ofFn fun i : Fin rank =>
      (history.pivotRows i).val) :
    rationalSelectedRowTranscriptStep.run
        (((rank, rows), (labels, selected)), column.val) =
      (List.ofFn fun row : Fin m =>
        (history.rowLabel (Equiv.swap pivot start row)).val,
       List.ofFn fun i : Fin (rank + 1) =>
        (rationalSelectOne history.pivotRows
          (history.rowLabel pivot) i).val) := by
  have hactive : rank < rows.length := by
    rw [history.rowCount, ← hstart]
    exact start.isLt
  have hfound : rationalColumnPivotProgram.run
      ((column.val, rank), rows) < rows.length := by
    rw [hchosen, history.rowCount]
    exact pivot.isLt
  rw [rationalSelectedRowTranscriptStep_run]
  simp only [ite_eq_left hactive, ite_eq_left hfound]
  simp only [Prod.mk.injEq]
  constructor
  · rw [hlabels]
    rw [hchosen]
    conv_lhs =>
      pattern rank
      rw [← hstart]
    rw [swapNatFramedList_rowLabels]
    rw [Equiv.swap_comm start pivot]
  · rw [hselected, selectedRows_ofFn_append]
    congr 1
    congr 1
    rw [hlabels]
    rw [hchosen]
    rw [List.getElem?_ofFn]
    simp [pivot.isLt]

end SymPlGH.Bridge
