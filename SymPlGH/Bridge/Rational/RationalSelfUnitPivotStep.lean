module

public import SymPlGH.Bridge.Rational.RationalHistoryColumnFinite
public import SymPlGH.Bridge.Rational.RationalGaussianPastRows

/-!
# Self-unit pivots of the rational Gaussian machine

When the active row already has a unit entry in the selected column,
the physical scan chooses that row. This is the local entry point for
the reversed inverse-tableau sweep.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical

variable {m n : ℕ}

/-- The first scanned row is selected when its coefficient is
nonzero. -/
theorem rationalColumnPivotProgram_self_of_nonzero
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m)
    (hentry : A start column ≠ 0) :
    rationalColumnPivotProgram.run
        ((column.val, start.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) =
      start.val := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  let values := rows.map fun row =>
    row[column.val]?.getD 0
  have hstart : start.val < values.length := by
    simp [values, rows]
  have hvalue : values[start.val] = A start column := by
    have hrowRows : start.val < rows.length := by
      simp [rows]
    have hcoordinate : values[start.val] =
        rationalRowCoordinate
          (rows[start.val]?.getD []) column.val := by
      simp [values, rationalRowCoordinate,
        List.getElem?_eq_getElem hrowRows]
    rw [hcoordinate]
    exact rationalAugmentedList_target_entry
      A b start column
  have hdrop : values.drop start.val =
      values[start.val] :: values.drop (start.val + 1) :=
    List.drop_eq_getElem_cons hstart
  rw [rationalColumnPivotProgram_run]
  change start.val +
    ((values.drop start.val).map
      (fun value => decide (value ≠ 0))).idxOf true =
    start.val
  rw [hdrop, List.map_cons, hvalue]
  simp [hentry]

/-- A unit pivot already at the active row invokes exactly the
finite suffix elimination, then advances the physical rank once. -/
theorem rationalHistoryPivotStep_selfUnit
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start : Fin m)
    (hunit : A start column = 1) :
    (rationalMatrixPivotColumnStepProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).run
        ((start.val,
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)),
          column.val) =
      (start.val + 1,
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            (rationalColumnEliminateFiniteFold
              A b column start
              (rationalMatrixSuffixFinTargets A b start)).matrix
            (rationalColumnEliminateFiniteFold
              A b column start
              (rationalMatrixSuffixFinTargets A b start)).rhs
            row)) := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  have hscan : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) = start.val :=
    rationalColumnPivotProgram_self_of_nonzero
      A b column start (by rw [hunit]; norm_num)
  have hswapA : rationalSwapRowsMatrix A start start = A := by
    ext row readColumn
    simp [rationalSwapRowsMatrix]
  have hswapB : rationalSwapRowsRHS b start start = b := by
    funext row
    simp [rationalSwapRowsRHS]
  have hscaleA : rationalScaleRowMatrix A start 1 = A := by
    ext row readColumn
    by_cases hrow : row = start
    · subst row
      simp [rationalScaleRowMatrix]
    · simp [rationalScaleRowMatrix, hrow]
  have hscaleB : rationalScaleRowRHS b start 1 = b := by
    funext row
    by_cases hrow : row = start
    · subst row
      simp [rationalScaleRowRHS]
    · simp [rationalScaleRowRHS, hrow]
  have hnormal :
      (rationalColumnPivotNormalizeProgram.run
        ((column.val, start.val), rows)).2 = rows := by
    have h := rationalColumnPivotNormalizeProgram_augmented
      A b column start start hscan
    simpa only [rows, hunit, inv_one, hswapA,
      hswapB, hscaleA, hscaleB] using h
  have hpassPivot :
      ((rationalMatrixPivotColumnProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((column.val, start.val), rows)).1 =
        start.val := by
    rw [rationalMatrixPivotColumnProgram_pivot_eq_scan]
    exact hscan
  have hpassRows :
      ((rationalMatrixPivotColumnProgram
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run
          ((column.val, start.val), rows)).2 =
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix
            (rationalColumnEliminateFiniteFold
              A b column start
              (rationalMatrixSuffixFinTargets A b start)).matrix
            (rationalColumnEliminateFiniteFold
              A b column start
              (rationalMatrixSuffixFinTargets A b start)).rhs
            row) := by
    rw [rationalMatrixPivotColumnProgram_run]
    simpa only [hnormal] using
      rationalHistoryColumnCap_augmented A b column start
  rw [rationalMatrixPivotColumnStepProgram_run]
  simp only [List.length_ofFn,
    ite_eq_left start.isLt]
  rw [hpassPivot]
  simp only [ite_eq_left start.isLt]
  exact Prod.ext rfl hpassRows

end SymPlGH.Bridge
