module

public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryColumn
public import SymPlGH.Bridge.Rational.RationalPivotMinorHistoryBitBound

/-!
# Inactive-row envelope through a scanned physical pivot

The fixed source-relative active-entry bound supplies the two input
entries of the newly normalized pivot row. Swapping active rows
preserves all old inactive entries. The ordinary suffix fold then
retains the same `6B+3` envelope for every inactive row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Exact matrix word printed by the fixed source-paid successful
column program, including its physical scan and swap. -/
theorem rationalHistoryColumnProgram_successful_output
    {m w rank : ℕ}
    {source : Matrix (Fin m) (Fin w) ℚ}
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory source rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin w) (pivot : Fin m)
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
    ((rationalMatrixPivotColumnProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((pivotColumn.val, start.val), rows)).2 =
      (foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn.val, start.val), scaled), targets)).2 := by
  dsimp only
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
  have hprinted := rationalHistoryColumnCap_exact
    pivotColumn.val start.val scaled hsource hcolumn
  rw [rationalMatrixPivotColumnProgram_run]
  change ((rationalMatrixSuffixEliminationFromSourceProgram
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent).run
      ((pivotColumn.val, start.val), normalized.2)).2 = _
  rw [hnormalize]
  exact congrArg Prod.snd hprinted

/-- If the inactive rows of a history obey the size bound, then after the swap, the scaling and the
    elimination of a successful column pass every row up to the new rank still obeys that bound. -/
theorem rationalPivotMinorHistory_scannedSuccessfulFold_inactiveBound
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin (n + 1))
    (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val)
    (hold : history.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) +
          1) ^ 2) + 3)) :
    let swapped :=
      (rationalColumnPivotSwapProgram.run
        ((pivotColumn.val, start.val), rows)).2
    let a := rationalRowCoordinate
      (swapped[start.val]?.getD []) pivotColumn.val
    let scaled := rationalMatrixScaleRowProgram.run
      ((a⁻¹, start.val), swapped)
    let targets := rationalMatrixSuffixTargetsProgram.run
      (start.val, scaled)
    let finalRows :=
      (foldWords rationalMatrixEliminationStepProgram.run
        (((pivotColumn.val, start.val), scaled), targets)).2
    ∀ row : Fin m, row.val < rank + 1 →
      ∀ column : Fin (n + 1),
      ratBitEncoding.size
        (rationalRowCoordinate
          (finalRows[row.val]?.getD []) column.val) ≤
        6 * (512 *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              (List.ofFn fun sourceRow : Fin m =>
                List.ofFn (rationalAugmentedMatrix
                  A b sourceRow)) + 1) ^ 2) + 3 := by
  dsimp only
  let activeBudget := 512 *
    ((listBitEncoding
      (listBitEncoding ratBitEncoding)).size
        (List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2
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
  let swappedHistory := history.swap pivot start
    hpivotActive (by omega)
  have hswappedBound : swappedHistory.InactiveBound
      (6 * activeBudget + 3) :=
    history.swap_inactiveBound pivot start
      hpivotActive (by omega)
      (6 * activeBudget + 3) hold
  have hsourceBound : ∀ column : Fin (n + 1),
      ratBitEncoding.size
        (rationalRowCoordinate
          (swapped[start.val]?.getD []) column.val) ≤
        activeBudget := by
    intro column
    exact swappedHistory.activeEntry_bitSize_le
      A b swapped start (by omega) column
  let a := rationalRowCoordinate
    (swapped[start.val]?.getD []) pivotColumn.val
  let scaled := rationalMatrixScaleRowProgram.run
    ((a⁻¹, start.val), swapped)
  let targets := rationalMatrixSuffixTargetsProgram.run
    (start.val, scaled)
  have hsourceNot : start.val ∉ targets :=
    rationalMatrixSuffixTargetsProgram_sourceNot
      start.val scaled
  have hafter : ∀ target ∈ targets,
      start.val < target := by
    intro target htarget
    exact (rationalMatrixSuffixTargetsProgram_mem_bounds
      start.val scaled target htarget).1
  have hresult :=
    rationalPivotMinorHistory_successfulFold_inactiveBound
      swappedHistory start hstart pivotColumn targets
      hsourceNot hafter activeBudget hsourceBound hswappedBound
  rw [hswapEq]
  exact hresult

/-- The inactive-row envelope holds for the actual fixed-capacity
column machine after a successful scan. -/
theorem RationalPivotMinorHistory.successfulColumn_inactiveBound
    {m n rank : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    {rows : List (List ℚ)}
    (history : RationalPivotMinorHistory
      (rationalAugmentedMatrix A b) rank rows)
    (start : Fin m) (hstart : start.val = rank)
    (pivotColumn : Fin (n + 1))
    (pivot : Fin m)
    (hchosen : rationalColumnPivotProgram.run
      ((pivotColumn.val, start.val), rows) = pivot.val)
    (hold : history.InactiveBound
      (6 * (512 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) +
          1) ^ 2) + 3)) :
    ∀ row : Fin m, row.val < rank + 1 →
      ∀ column : Fin (n + 1),
      ratBitEncoding.size
        (rationalRowCoordinate
          (((rationalMatrixPivotColumnProgram
            rationalHistoryColumnCapConstant
            rationalHistoryColumnCapExponent).run
              ((pivotColumn.val, start.val), rows)).2[row.val]?.getD [])
          column.val) ≤
        6 * (512 *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size
              (List.ofFn fun sourceRow : Fin m =>
                List.ofFn (rationalAugmentedMatrix
                  A b sourceRow)) + 1) ^ 2) + 3 := by
  have houtput := rationalHistoryColumnProgram_successful_output
    history start hstart pivotColumn pivot hchosen
  have hbound :=
    rationalPivotMinorHistory_scannedSuccessfulFold_inactiveBound
      A b history start hstart pivotColumn pivot hchosen hold
  intro row hrow column
  rw [houtput]
  exact hbound row hrow column

end SymPlGH.Bridge
