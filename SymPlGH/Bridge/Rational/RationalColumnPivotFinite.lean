module

public import SymPlGH.Bridge.Rational.RationalColumnEliminateFinite

/-!
# Finite-system meaning of a source-paid pivot normalization

For an aligned augmented matrix, a successful physical column scan
prints the semantic row swap followed by a nonzero row scaling. The
same two elementary moves preserve every solution of the original
inhomogeneous rational system.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- The pivot found by the column pivot program is nonzero. -/
theorem rationalColumnPivotProgram_finite_entry_nonzero
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) =
        pivot.val) :
    A pivot column ≠ 0 := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  have hlen : rows.length = m := by simp [rows]
  have hfound : rationalColumnPivotProgram.run
      ((column.val, start.val), rows) < rows.length := by
    dsimp only [rows]
    simp only [List.length_ofFn]
    rw [hpivot]
    exact pivot.isLt
  have hstart : start.val ≤ rows.length := by
    simpa only [hlen] using Nat.le_of_lt start.isLt
  have hcell := rationalColumnPivotProgram_cell_nonzero
    column.val start.val rows hstart
      hfound
  rw [hpivot] at hcell
  simpa only [rows,
    rationalAugmentedList_target_entry] using hcell

/-- The actual normalized matrix is an elementary swap and scale of
the supplied finite inhomogeneous system. -/
theorem rationalColumnPivotNormalizeProgram_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) =
        pivot.val) :
    (rationalColumnPivotNormalizeProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row))).2 =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalScaleRowMatrix
            (rationalSwapRowsMatrix A pivot start)
            start (A pivot column)⁻¹)
          (rationalScaleRowRHS
            (rationalSwapRowsRHS b pivot start)
            start (A pivot column)⁻¹) row) := by
  let rows := List.ofFn fun row : Fin m =>
    List.ofFn (rationalAugmentedMatrix A b row)
  let swappedA := rationalSwapRowsMatrix A pivot start
  let swappedB := rationalSwapRowsRHS b pivot start
  have hswap := rationalMatrixSwapRowsProgram_augmented
    A b pivot start
  have hentry : rationalRowCoordinate
      ((rationalMatrixSwapRowsProgram.run
        ((pivot.val, start.val), rows))[start.val]?.getD [])
        column.val = A pivot column := by
    rw [hswap]
    rw [rationalAugmentedList_target_entry]
    simp [rationalSwapRowsMatrix]
  rw [rationalColumnPivotNormalizeProgram_run]
  simp only [hpivot]
  have hpivotBound' : pivot.val <
      (List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix A b row)).length := by
    simp
  rw [ite_eq_left hpivotBound']
  rw [rationalColumnPivotSwapProgram_run]
  simp only [hpivot]
  rw [ite_eq_left hpivotBound']
  rw [hentry]
  rw [hswap]
  exact rationalMatrixScaleRowProgram_augmented
    swappedA swappedB start (A pivot column)⁻¹

/-- A found pivot gives a nonzero scaling factor and leaves the
solution set unchanged after the semantic swap and scale. -/
theorem rationalColumnPivotNormalizeProgram_solution_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (column : Fin n) (start pivot : Fin m)
    (hpivot : rationalColumnPivotProgram.run
      ((column.val, start.val),
        List.ofFn fun row : Fin m =>
          List.ofFn (rationalAugmentedMatrix A b row)) =
        pivot.val)
    (x : Fin n → ℚ) :
    RationalSystem
      (rationalScaleRowMatrix
        (rationalSwapRowsMatrix A pivot start)
        start (A pivot column)⁻¹)
      (rationalScaleRowRHS
        (rationalSwapRowsRHS b pivot start)
        start (A pivot column)⁻¹) x ↔
      RationalSystem A b x := by
  have hentry := rationalColumnPivotProgram_finite_entry_nonzero
    A b column start pivot hpivot
  rw [rationalScaleRow_solution_iff
    (rationalSwapRowsMatrix A pivot start)
    (rationalSwapRowsRHS b pivot start)
    x start (A pivot column)⁻¹ (inv_ne_zero hentry)]
  exact rationalSwapRows_solution_iff A b x pivot start

end SymPlGH.Bridge
