module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistory
public import SymPlGH.Bridge.Rational.RationalPhysicalSelectedMinorStep
public import SymPlGH.Bridge.Rational.RationalFirstPivotRowLength

/-!
# Successful physical pivot extends a minor history

The pivot row is already in the chosen physical source position.
The selected target list covers every later physical row. The
actual source scale and ordinary elimination fold then extend the
selected-row and selected-column maps by one, preserving the exact
active-row minor formula. A preceding physical swap is handled by
`RationalPivotMinorHistory.swap`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The history after a successful pivot, of one higher rank. -/
noncomputable def RationalPivotMinorHistory.successfulFold
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w)
    (hpivot : rationalRowCoordinate
      (rows[start.val]?.getD []) pivotColumn.val ≠ 0)
    (targets : List ℕ)
    (hnodup : targets.Nodup)
    (hsourceNot : start.val ∉ targets)
    (hcover : ∀ row : Fin m,
      rank + 1 ≤ row.val → row.val ∈ targets) :
    RationalPivotMinorHistory source (rank + 1)
      ((foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn.val, start.val),
          rationalMatrixScaleRowProgram.run
            (((rationalRowCoordinate
              (rows[start.val]?.getD []) pivotColumn.val)⁻¹,
                start.val), rows)), targets)).2) := by
  let a := rationalRowCoordinate
    (rows[start.val]?.getD []) pivotColumn.val
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, start.val), rows)
  let finalRows :=
    (foldWords rationalMatrixEliminationStepProgram.run
      (((pivotColumn.val, start.val), scaled), targets)).2
  change RationalPivotMinorHistory source (rank + 1) finalRows
  have hstartBound : start.val < rows.length := by
    rw [history.rowCount]
    exact start.isLt
  have hstartActive : rank ≤ start.val := by omega
  let newRows := rationalSelectOne history.pivotRows
    (history.rowLabel start)
  let newColumns := rationalSelectOne history.pivotColumns
    pivotColumn
  have hstartEntry := history.activeEntry
    start hstartActive pivotColumn
  have hnewBase :
      (source.submatrix newRows newColumns).det ≠ 0 := by
    intro hzero
    change a = _ at hstartEntry
    rw [hzero, zero_div] at hstartEntry
    exact hpivot hstartEntry
  refine {
    rowCount := ?_
    rowWidth := ?_
    rowLabel := history.rowLabel
    pivotRows := newRows
    pivotColumns := newColumns
    prefixNonzero := hnewBase
    activeEntry := ?_ }
  · rw [rationalMatrixEliminationFold_length,
      rationalMatrixScaleRowProgram_length]
    exact history.rowCount
  · intro row
    have hrow : row.val < rows.length := by
      rw [history.rowCount]
      exact row.isLt
    have hshape := rationalNormalizedEliminationFold_rowLength
      pivotColumn.val start.val row.val rows targets hrow
    change (finalRows[row.val]?.getD []).length =
      (rows[row.val]?.getD []).length at hshape
    rw [hshape]
    exact history.rowWidth row
  · intro row hactive column
    have hrow : row.val < rows.length := by
      rw [history.rowCount]
      exact row.isLt
    have hcolumn : column.val <
        (rows[row.val]?.getD []).length := by
      rw [history.rowWidth row]
      exact column.isLt
    have hrowOld : rank ≤ row.val := by omega
    have hrowVisited : row.val ∈ targets := hcover row hactive
    let extraRows : Fin 2 → Fin m :=
      fun i => if i = 0 then history.rowLabel start
        else history.rowLabel row
    let extraColumns : Fin 2 → Fin w :=
      fun i => if i = 0 then pivotColumn else column
    let N := rationalSelectedFiniteBorderedTable source
      history.pivotRows history.pivotColumns
      extraRows extraColumns
    have hpp : rationalRowCoordinate
        (rows[start.val]?.getD []) pivotColumn.val =
        N 0 0 /
          (source.submatrix history.pivotRows
            history.pivotColumns).det := by
      simpa [N, extraRows, extraColumns,
        rationalSelectedFiniteBorderedTable] using
          history.activeEntry start hstartActive pivotColumn
    have hpq : rationalRowCoordinate
        (rows[start.val]?.getD []) column.val =
        N 0 1 /
          (source.submatrix history.pivotRows
            history.pivotColumns).det := by
      simpa [N, extraRows, extraColumns,
        rationalSelectedFiniteBorderedTable] using
          history.activeEntry start hstartActive column
    have hip : rationalRowCoordinate
        (rows[row.val]?.getD []) pivotColumn.val =
        N 1 0 /
          (source.submatrix history.pivotRows
            history.pivotColumns).det := by
      simpa [N, extraRows, extraColumns,
        rationalSelectedFiniteBorderedTable] using
          history.activeEntry row hrowOld pivotColumn
    have hiq : rationalRowCoordinate
        (rows[row.val]?.getD []) column.val =
        N 1 1 /
          (source.submatrix history.pivotRows
            history.pivotColumns).det := by
      simpa [N, extraRows, extraColumns,
        rationalSelectedFiniteBorderedTable] using
          history.activeEntry row hrowOld column
    have hN00 : N 0 0 ≠ 0 := by
      intro hzero
      rw [hzero, zero_div] at hpp
      exact hpivot hpp
    have hphysical := rational_physical_selected_minor_step
      source history.pivotRows history.pivotColumns
      extraRows extraColumns N rfl 1
      pivotColumn.val start.val row.val column.val rows targets
      hnodup hsourceNot hrowVisited hstartBound hrow hcolumn
      (by norm_num) history.prefixNonzero hN00
      (by simpa only [one_mul] using hpp)
      (by simpa only [one_mul] using hpq)
      (by simpa only [one_mul] using hip)
      (by simpa only [one_mul] using hiq)
    dsimp only at hphysical
    simp only [one_mul] at hphysical
    change rationalRowCoordinate
      (finalRows[row.val]?.getD []) column.val = _
    rw [hphysical]
    have hrowMap : rationalSelectOne newRows
        (history.rowLabel row) =
        rationalSelectTwo history.pivotRows extraRows := by
      exact rationalSelectOne_append
        history.pivotRows (history.rowLabel start)
          (history.rowLabel row)
    have hcolumnMap : rationalSelectOne newColumns
        column =
        rationalSelectTwo history.pivotColumns extraColumns := by
      exact rationalSelectOne_append
        history.pivotColumns pivotColumn column
    rw [hrowMap, hcolumnMap]
    change rationalSelectedFiniteDoubleMinor source
        history.pivotRows history.pivotColumns
          extraRows extraColumns / N 0 0 =
      rationalSelectedFiniteDoubleMinor source
        history.pivotRows history.pivotColumns
          extraRows extraColumns /
        (source.submatrix newRows newColumns).det
    have hdenom : N 0 0 =
        (source.submatrix newRows newColumns).det := by
      simp [N, extraRows, extraColumns,
        rationalSelectedFiniteBorderedTable, newRows, newColumns]
    rw [hdenom]

end SymPlGH.Bridge
