module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryColumn

/-!
# No-pivot branch of a physical rational column pass

If a scan returns the row-count sentinel, every suffix target has
zero in the selected column. Its elimination multiplier is zero,
so the ordinary suffix fold is the identity. The source-paid column
program consequently preserves the matrix word whenever its
rectangular-input exactness theorem applies.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem list_mapIdx_id {α : Type*} (xs : List α) :
    xs.mapIdx (fun _ value => value) = xs := by
  rw [List.mapIdx_eq_ofFn]
  exact List.ofFn_getElem

/-- Eliminating with a target whose entry is zero leaves the rows unchanged. -/
theorem rationalColumnEliminateRowProgram_zeroTarget
    (column source target : ℕ)
    (rows : List (List ℚ))
    (hzero : rationalRowCoordinate
      (rows[target]?.getD []) column = 0) :
    rationalColumnEliminateRowProgram.run
      (((column, source), target), rows) = rows := by
  rw [rationalColumnEliminateRowProgram_run, hzero]
  simp [rationalMatrixAddRowProgram_run,
    rationalListAxpyProgram_run, rationalRowCoordinate]
  simp [list_mapIdx_id]

/-- Every suffix target of a sentinel scan has a zero selected entry
in the original physical matrix. -/
theorem rationalColumnPivotProgram_sentinel_suffixZero
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start ≤ rows.length)
    (hnone : rationalColumnPivotProgram.run
      ((column, start), rows) = rows.length)
    (target : ℕ)
    (htarget : target ∈ rationalMatrixSuffixTargetsProgram.run
      (start, rows)) :
    rationalRowCoordinate (rows[target]?.getD []) column = 0 := by
  let values := rows.map fun row =>
    rationalRowCoordinate row column
  have hscan := (rationalColumnPivotProgram_eq_rowCount_iff
    column start rows hstart).mp hnone
  have hbounds := rationalMatrixSuffixTargetsProgram_mem_bounds
    start rows target htarget
  have hposition : start + (target - start) = target := by
    omega
  have hoffset : target - start <
      (values.drop start).length := by
    simp [values]
    omega
  have hzero := hscan
    ((values.drop start)[target - start])
      (List.getElem_mem hoffset)
  rw [List.getElem_drop] at hzero
  have htargetValues : target < values.length := by
    simpa [values] using hbounds.2
  have hvalue : values[target] = 0 := by
    simpa only [hposition] using hzero
  have htargetValue : values[target] =
      rationalRowCoordinate (rows[target]?.getD []) column := by
    simp [values, rationalRowCoordinate,
      List.getElem?_eq_getElem hbounds.2]
  rw [htargetValue] at hvalue
  exact hvalue

/-- A physical elimination list whose selected target entries are
already zero leaves the entire matrix word unchanged. -/
theorem rationalMatrixEliminationFold_zeroTargets
    (column source : ℕ) (rows : List (List ℚ))
    (targets : List ℕ)
    (hzero : ∀ target ∈ targets,
      rationalRowCoordinate (rows[target]?.getD []) column = 0) :
    (foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), rows), targets)).2 = rows := by
  induction targets with
  | nil => rfl
  | cons target rest ih =>
      have htarget := hzero target (by simp)
      have hrest : ∀ next ∈ rest,
          rationalRowCoordinate (rows[next]?.getD []) column = 0 := by
        intro next hnext
        exact hzero next (by simp [hnext])
      change (foldWords rationalMatrixEliminationStepProgram.run
        (((column, source),
          rationalColumnEliminateRowProgram.run
            (((column, source), target), rows)), rest)).2 = rows
      rw [rationalColumnEliminateRowProgram_zeroTarget
        column source target rows htarget]
      exact ih hrest

/-- A sentinel column pass returns exactly the input matrix, once
the source-paid suffix program has its ordinary-fold exactness. -/
theorem rationalMatrixPivotColumnProgram_sentinel_noop_of_exact
    (constant exponent column start : ℕ)
    (rows : List (List ℚ))
    (hstart : start ≤ rows.length)
    (hnone : rationalColumnPivotProgram.run
      ((column, start), rows) = rows.length)
    (hExact :
      (rationalMatrixSuffixEliminationFromSourceProgram
        constant exponent).run ((column, start), rows) =
        foldWords rationalMatrixEliminationStepProgram.run
          (((column, start), rows),
            rationalMatrixSuffixTargetsProgram.run
              (start, rows))) :
    ((rationalMatrixPivotColumnProgram
      constant exponent).run ((column, start), rows)).2 = rows := by
  have hnormalized := rationalColumnPivotNormalizeProgram_sentinel
    column start rows hnone
  have hzeros : ∀ target ∈
      rationalMatrixSuffixTargetsProgram.run (start, rows),
      rationalRowCoordinate (rows[target]?.getD []) column = 0 := by
    intro target htarget
    exact rationalColumnPivotProgram_sentinel_suffixZero
      column start rows hstart hnone target htarget
  have hfold := rationalMatrixEliminationFold_zeroTargets
    column start rows
      (rationalMatrixSuffixTargetsProgram.run (start, rows))
      hzeros
  rw [rationalMatrixPivotColumnProgram_run]
  change ((rationalMatrixSuffixEliminationFromSourceProgram
    constant exponent).run
      ((column, start),
        (rationalColumnPivotNormalizeProgram.run
          ((column, start), rows)).2)).2 = rows
  rw [hnormalized, hExact]
  exact hfold

/-- A sentinel scan of a rectangular history leaves the actual
fixed-capacity column machine's matrix unchanged. -/
theorem RationalPivotMinorHistory.sentinelColumn_output
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    ((rationalMatrixPivotColumnProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((column.val, start.val), rows)).2 = rows := by
  have hstart : start.val < rows.length := by
    rw [history.rowCount]
    exact start.isLt
  have hcolumn : ∀ target ∈
      rationalMatrixSuffixTargetsProgram.run
        (start.val, rows),
      column.val < (rows[target]?.getD []).length := by
    intro target htarget
    have htargetBound :=
      (rationalMatrixSuffixTargetsProgram_mem_bounds
        start.val rows target htarget).2
    have htargetFin : target < m := by
      rw [← history.rowCount]
      exact htargetBound
    rw [history.rowWidth ⟨target, htargetFin⟩]
    exact column.isLt
  have hExact := rationalHistoryColumnCap_exact
    column.val start.val rows hstart hcolumn
  exact rationalMatrixPivotColumnProgram_sentinel_noop_of_exact
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent
    column.val start.val rows
    (Nat.le_of_lt hstart) hnone hExact

/-- The same fixed source-paid column machine preserves a
rectangular pivot-minor history when its scan has no pivot. -/
noncomputable def RationalPivotMinorHistory.sentinelColumnWithColumns
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    { next : RationalPivotMinorHistory source rank
        (((rationalMatrixPivotColumnProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run
            ((column.val, start.val), rows)).2) //
      next.pivotColumns = history.pivotColumns ∧
      next.pivotRows = history.pivotRows ∧
      next.rowLabel = history.rowLabel } := by
  rw [history.sentinelColumn_output start column hnone]
  exact ⟨history, rfl, rfl, rfl⟩

/-- The history after a column step with no pivot. -/
noncomputable def RationalPivotMinorHistory.sentinelColumn
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    RationalPivotMinorHistory source rank
      (((rationalMatrixPivotColumnProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((column.val, start.val), rows)).2) :=
  (history.sentinelColumnWithColumns start column hnone).val

/-- A column pass that finds no pivot leaves the pivot columns of the history unchanged. -/
theorem RationalPivotMinorHistory.sentinelColumn_pivotColumns
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    (history.sentinelColumn start column hnone).pivotColumns =
      history.pivotColumns :=
  (history.sentinelColumnWithColumns start column hnone).property.1

/-- When the column pivot search finds no pivot, the sentinel column step keeps the pivot rows of
    the history. -/
theorem RationalPivotMinorHistory.sentinelColumn_pivotRows
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    (history.sentinelColumn start column hnone).pivotRows =
      history.pivotRows :=
  (history.sentinelColumnWithColumns start column hnone).property.2.1

/-- When the column pivot search finds no pivot, the sentinel column step keeps the row labels of
    the history. -/
theorem RationalPivotMinorHistory.sentinelColumn_rowLabel
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (column : Fin w)
    (hnone : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = rows.length) :
    (history.sentinelColumn start column hnone).rowLabel =
      history.rowLabel :=
  (history.sentinelColumnWithColumns start column hnone).property.2.2

end SymPlGH.Bridge
