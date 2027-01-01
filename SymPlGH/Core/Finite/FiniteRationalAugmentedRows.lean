module

public import SymPlGH.Core.Finite.FiniteRationalRowTrace

/-!
# Finite augmented rational rows

Appending the right-hand side as one final column lets the same
source-paid matrix editors operate on an inhomogeneous system.
The semantic row moves commute with this encoding.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {m n : ℕ}

/-- Coefficients followed by the right-hand side in the final column. -/
def rationalAugmentedMatrix
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    Matrix (Fin m) (Fin (n + 1)) ℚ :=
  fun row column =>
    if h : column.val < n then A row ⟨column.val, h⟩
    else b row

/-- The augmented matrix agrees with `A` on the original columns. -/
@[simp] theorem rationalAugmentedMatrix_castSucc
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (row : Fin m) (column : Fin n) :
    rationalAugmentedMatrix A b row column.castSucc =
      A row column := by
  simp [rationalAugmentedMatrix]

/-- The last column of the augmented matrix is the right-hand side. -/
@[simp] theorem rationalAugmentedMatrix_last
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (row : Fin m) :
    rationalAugmentedMatrix A b row (Fin.last n) =
      b row := by
  simp [rationalAugmentedMatrix]

/-- Swapping two rows of a rational system and then forming the augmented matrix is swapping the
    same rows of the augmented matrix. -/
theorem rationalAugmentedMatrix_swap
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (first second : Fin m) :
    rationalAugmentedMatrix
        (rationalSwapRowsMatrix A first second)
        (rationalSwapRowsRHS b first second) =
      rationalSwapRowsMatrix
        (rationalAugmentedMatrix A b) first second := by
  ext row column
  by_cases hcolumn : column.val < n
  · simp [rationalAugmentedMatrix, hcolumn,
      rationalSwapRowsMatrix]
  · simp [rationalAugmentedMatrix, hcolumn,
      rationalSwapRowsMatrix, rationalSwapRowsRHS]

/-- Scaling a row of a rational system and then forming the augmented matrix is scaling the same
    row of the augmented matrix. -/
theorem rationalAugmentedMatrix_scale
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (target : Fin m) (scalar : ℚ) :
    rationalAugmentedMatrix
        (rationalScaleRowMatrix A target scalar)
        (rationalScaleRowRHS b target scalar) =
      rationalScaleRowMatrix
        (rationalAugmentedMatrix A b) target scalar := by
  ext row column
  by_cases hcolumn : column.val < n
  · by_cases hrow : row = target
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalScaleRowMatrix, hrow]
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalScaleRowMatrix, hrow]
  · by_cases hrow : row = target
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalScaleRowMatrix, rationalScaleRowRHS, hrow]
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalScaleRowMatrix, rationalScaleRowRHS, hrow]

/-- Adding a multiple of one row to another in a rational system and then forming the augmented
    matrix is the same row addition on the augmented matrix. -/
theorem rationalAugmentedMatrix_add
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (target source : Fin m) (scalar : ℚ) :
    rationalAugmentedMatrix
        (rationalAddRowMatrix A target source scalar)
        (rationalAddRowRHS b target source scalar) =
      rationalAddRowMatrix
        (rationalAugmentedMatrix A b) target source scalar := by
  ext row column
  by_cases hcolumn : column.val < n
  · by_cases hrow : row = target
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalAddRowMatrix, hrow]
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalAddRowMatrix, hrow]
  · by_cases hrow : row = target
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalAddRowMatrix, rationalAddRowRHS, hrow]
    · simp [rationalAugmentedMatrix, hcolumn,
        rationalAddRowMatrix, rationalAddRowRHS, hrow]

end SymPlGH.Core
