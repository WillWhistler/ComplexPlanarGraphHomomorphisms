module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryInactiveBound
public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnProgram

/-!
# Pivot-minor history through a physical column search

The selected row of a successful physical pivot search is swapped
into the source position, then the ordinary suffix fold extends the
history. The source-paid wrapper is related to this ordinary update
by the checked exactness theorem for rectangular rows.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold


/-- Fixed cap parameters for the universal rectangular one-column
source exactness theorem. -/
noncomputable def rationalHistoryColumnCapConstant : ℕ :=
  Classical.choose rationalMatrixSuffixEliminationFromSource_exact

/-- The exponent of the column-search cap. -/
noncomputable def rationalHistoryColumnCapExponent : ℕ :=
  Classical.choose
    (Classical.choose_spec
      rationalMatrixSuffixEliminationFromSource_exact)

/-- When every suffix row is long enough to have the column, the source-capped suffix elimination
    returns the uncapped elimination fold over the suffix rows. -/
theorem rationalHistoryColumnCap_exact
    (column start : ℕ) (rows : List (List ℚ))
    (hstart : start < rows.length)
    (hcolumn : ∀ target ∈
      rationalMatrixSuffixTargetsProgram.run (start, rows),
      column < (rows[target]?.getD []).length) :
    (rationalMatrixSuffixEliminationFromSourceProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((column, start), rows) =
      foldWords rationalMatrixEliminationStepProgram.run
        (((column, start), rows),
          rationalMatrixSuffixTargetsProgram.run (start, rows)) := by
  exact (Classical.choose_spec
    (Classical.choose_spec
      rationalMatrixSuffixEliminationFromSource_exact))
        column start rows hstart hcolumn

/-- The suffix targets cover every row after the start. -/
theorem rationalMatrixSuffixTargetsProgram_cover
    (start row : ℕ) (rows : List (List ℚ))
    (hrow : row < rows.length)
    (hafter : start < row) :
    row ∈ rationalMatrixSuffixTargetsProgram.run (start, rows) := by
  rw [rationalMatrixSuffixTargetsProgram_run]
  have hindex : row - (start + 1) <
      ((List.range rows.length).drop (start + 1)).length := by
    simp only [List.length_drop, List.length_range]
    omega
  apply List.mem_iff_getElem.mpr
  refine ⟨row - (start + 1), hindex, ?_⟩
  rw [List.getElem_drop, List.getElem_range]
  omega

/-- The start row is not a suffix target. -/
theorem rationalMatrixSuffixTargetsProgram_sourceNot
    (start : ℕ) (rows : List (List ℚ)) :
    start ∉ rationalMatrixSuffixTargetsProgram.run
      (start, rows) := by
  intro hmem
  have hbounds := (rationalMatrixSuffixTargetsProgram_mem_bounds
    start rows start hmem).1
  omega

/-- A successful physical scan and row swap, followed by the
ordinary normalized suffix fold, extends the pivot-minor history.
The source-paid suffix program is handled by a separate exactness
comparison. -/
noncomputable def RationalPivotMinorHistory.scannedSuccessfulFoldWithColumns
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w)
    (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val) :
    let swapped :=
      (rationalColumnPivotSwapProgram.run
        ((pivotColumn.val, start.val), rows)).2
    let a := rationalRowCoordinate
      (swapped[start.val]?.getD []) pivotColumn.val
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, start.val), swapped)
    let targets := rationalMatrixSuffixTargetsProgram.run
      (start.val, scaled)
    { next : RationalPivotMinorHistory source (rank + 1)
        ((foldWords rationalMatrixEliminationStepProgram.run
          (((pivotColumn.val, start.val), scaled), targets)).2) //
      next.pivotColumns =
        rationalSelectOne history.pivotColumns pivotColumn ∧
      next.pivotRows = rationalSelectOne history.pivotRows
        (history.rowLabel pivot) ∧
      next.rowLabel =
        (Equiv.swap pivot start).trans history.rowLabel } := by
  dsimp only
  have hstartBound : start.val < rows.length := by
    rw [history.rowCount]
    exact start.isLt
  have hfound : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) < rows.length := by
    rw [hchosen, history.rowCount]
    exact pivot.isLt
  have hpivotActive : rank ≤ pivot.val := by
    have hscanStart : start.val ≤
        rationalColumnPivotProgram.run
          ((pivotColumn.val, start.val), rows) := by
      rw [rationalColumnPivotProgram_run]
      omega
    rw [hchosen] at hscanStart
    omega
  let swapped := rationalMatrixSwapRowsProgram.run
    ((pivot.val, start.val), rows)
  have hswapEq :
      (rationalColumnPivotSwapProgram.run
        ((pivotColumn.val, start.val), rows)).2 = swapped := by
    have hpivotBound : pivot.val < rows.length := by
      simpa only [hchosen] using hfound
    rw [rationalColumnPivotSwapProgram_run]
    simp [hchosen, hpivotBound, swapped]
  have hpivotNonzero : rationalRowCoordinate
      (swapped[start.val]?.getD []) pivotColumn.val ≠ 0 := by
    have hcell := rationalColumnPivotSwapProgram_start_nonzero
      pivotColumn.val start.val rows hstartBound hfound
    rw [hswapEq] at hcell
    exact hcell
  let swappedHistory := history.swap pivot start
    hpivotActive (by omega)
  let a := rationalRowCoordinate
    (swapped[start.val]?.getD []) pivotColumn.val
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, start.val), swapped)
  let targets := rationalMatrixSuffixTargetsProgram.run
    (start.val, scaled)
  have hcover : ∀ row : Fin m,
      rank + 1 ≤ row.val → row.val ∈ targets := by
    intro row hrow
    apply rationalMatrixSuffixTargetsProgram_cover
    · rw [rationalMatrixScaleRowProgram_length,
        swappedHistory.rowCount]
      exact row.isLt
    · omega
  have hsourceNot : start.val ∉ targets :=
    rationalMatrixSuffixTargetsProgram_sourceNot
      start.val scaled
  have hnodup : targets.Nodup :=
    rationalMatrixSuffixTargetsProgram_nodup
      start.val scaled
  rw [hswapEq]
  refine ⟨swappedHistory.successfulFold start hstart
    pivotColumn hpivotNonzero targets
      hnodup hsourceNot hcover, ?_, ?_, ?_⟩
  · rfl
  · change rationalSelectOne history.pivotRows
        (history.rowLabel ((Equiv.swap pivot start) start)) = _
    simp
  · rfl

/-- One fixed source-paid column machine prints a rank-plus-one
minor-history state whenever its physical pivot scan succeeds. -/
noncomputable def rationalPivotMinorHistorySuccessfulColumnProgram :
    Σ constant : ℕ, Σ exponent : ℕ,
      ∀ {m w rank : ℕ}
        {source : Matrix (Fin m) (Fin w) ℚ}
        {rows : List (List ℚ)}
        (history : RationalPivotMinorHistory source rank rows)
        (start : Fin m) (_hstart : start.val = rank)
        (pivotColumn : Fin w) (pivot : Fin m)
        (_hchosen : rationalColumnPivotProgram.run
          ((pivotColumn.val, start.val), rows) = pivot.val),
      { next : RationalPivotMinorHistory source (rank + 1)
          (((rationalMatrixPivotColumnProgram
            constant exponent).run
              ((pivotColumn.val, start.val), rows)).2) //
        next.pivotColumns =
          rationalSelectOne history.pivotColumns pivotColumn ∧
        next.pivotRows = rationalSelectOne history.pivotRows
          (history.rowLabel pivot) ∧
        next.rowLabel =
          (Equiv.swap pivot start).trans history.rowLabel } := by
  let constant := rationalHistoryColumnCapConstant
  let exponent := rationalHistoryColumnCapExponent
  have hExact := rationalHistoryColumnCap_exact
  refine ⟨constant, exponent, ?_⟩
  intro m w rank source rows history start hstart
    pivotColumn pivot hchosen
  let normalized := rationalColumnPivotNormalizeProgram.run
    ((pivotColumn.val, start.val), rows)
  let swapped :=
    (rationalColumnPivotSwapProgram.run
      ((pivotColumn.val, start.val), rows)).2
  let a := rationalRowCoordinate
    (swapped[start.val]?.getD []) pivotColumn.val
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, start.val), swapped)
  let targets := rationalMatrixSuffixTargetsProgram.run
    (start.val, scaled)
  have hstartBound : start.val < rows.length := by
    rw [history.rowCount]
    exact start.isLt
  have hfound : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) < rows.length := by
    rw [hchosen, history.rowCount]
    exact pivot.isLt
  have hnormalize : normalized.2 = scaled := by
    dsimp only [normalized, scaled, a, swapped]
    rw [rationalColumnPivotNormalizeProgram_run]
    simp only [ite_eq_left hfound]
  have hswapEq : swapped = rationalMatrixSwapRowsProgram.run
      ((pivot.val, start.val), rows) := by
    have hpivotBound : pivot.val < rows.length := by
      simpa only [hchosen] using hfound
    dsimp only [swapped]
    rw [rationalColumnPivotSwapProgram_run]
    simp [hchosen, hpivotBound]
  have hswappedHistory : RationalPivotMinorHistory
      source rank swapped := by
    have hpivotActive : rank ≤ pivot.val := by
      have hscanStart : start.val ≤
          rationalColumnPivotProgram.run
            ((pivotColumn.val, start.val), rows) := by
        rw [rationalColumnPivotProgram_run]
        omega
      rw [hchosen] at hscanStart
      omega
    rw [hswapEq]
    exact history.swap pivot start hpivotActive (by omega)
  have hscaledLength : scaled.length = m := by
    rw [rationalMatrixScaleRowProgram_length]
    exact hswappedHistory.rowCount
  have hsource : start.val < scaled.length := by
    rw [hscaledLength]
    exact start.isLt
  have hcolumn : ∀ target ∈ targets,
      pivotColumn.val < (scaled[target]?.getD []).length := by
    intro target htarget
    have htargetBound :=
      (rationalMatrixSuffixTargetsProgram_mem_bounds
        start.val scaled target htarget).2
    have htargetFin : target < m := by
      rw [← hscaledLength]
      exact htargetBound
    let row : Fin m := ⟨target, htargetFin⟩
    have hrowSwapped : target < swapped.length := by
      rw [hswappedHistory.rowCount]
      exact htargetFin
    rw [rationalMatrixScaleRowProgram_rowLength
      a⁻¹ start.val target swapped hrowSwapped]
    rw [hswappedHistory.rowWidth row]
    exact pivotColumn.isLt
  have hprinted := hExact pivotColumn.val start.val
    scaled hsource hcolumn
  have hprogramRows :
      ((rationalMatrixPivotColumnProgram
        constant exponent).run
          ((pivotColumn.val, start.val), rows)).2 =
      (foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn.val, start.val), scaled), targets)).2 := by
    rw [rationalMatrixPivotColumnProgram_run]
    change ((rationalMatrixSuffixEliminationFromSourceProgram
      constant exponent).run
        ((pivotColumn.val, start.val), normalized.2)).2 = _
    rw [hnormalize]
    exact congrArg Prod.snd hprinted
  rw [hprogramRows]
  have hscanned := history.scannedSuccessfulFoldWithColumns
    start hstart pivotColumn pivot hchosen
  dsimp only at hscanned
  exact hscanned

/-- The history after a successful column step. -/
noncomputable def RationalPivotMinorHistory.successfulColumn
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w) (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val) :
    RationalPivotMinorHistory source (rank + 1)
      (((rationalMatrixPivotColumnProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((pivotColumn.val, start.val), rows)).2) := by
  exact (rationalPivotMinorHistorySuccessfulColumnProgram.2.2
    history start hstart pivotColumn pivot hchosen).val

set_option maxHeartbeats 1600000 in
/-- A successful column pass adds the column to the pivot columns of the history. -/
theorem RationalPivotMinorHistory.successfulColumn_pivotColumns
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w) (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val) :
    (history.successfulColumn start hstart
      pivotColumn pivot hchosen).pivotColumns =
      rationalSelectOne history.pivotColumns pivotColumn :=
  (rationalPivotMinorHistorySuccessfulColumnProgram.2.2
    history start hstart pivotColumn pivot hchosen).property.1

set_option maxHeartbeats 1600000 in
/-- After a successful column step at the chosen pivot, the pivot rows are the old ones with the
    label of `pivot` selected. -/
theorem RationalPivotMinorHistory.successfulColumn_pivotRows
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w) (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val) :
    (history.successfulColumn start hstart
      pivotColumn pivot hchosen).pivotRows =
      rationalSelectOne history.pivotRows
        (history.rowLabel pivot) :=
  (rationalPivotMinorHistorySuccessfulColumnProgram.2.2
    history start hstart pivotColumn pivot hchosen).property.2.1

set_option maxHeartbeats 1600000 in
/-- After a successful column step, the row labelling is the old one precomposed with the swap of
    `pivot` and `start`. -/
theorem RationalPivotMinorHistory.successfulColumn_rowLabel
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w) (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val) :
    (history.successfulColumn start hstart
      pivotColumn pivot hchosen).rowLabel =
      (Equiv.swap pivot start).trans history.rowLabel :=
  (rationalPivotMinorHistorySuccessfulColumnProgram.2.2
    history start hstart pivotColumn pivot hchosen).property.2.2

end SymPlGH.Bridge
