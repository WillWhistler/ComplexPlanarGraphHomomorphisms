module

public import SymPlGH.Bridge.Rational.RationalMatrixRowOperationFinitePresentation
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows

/-!
# Physical edits of augmented rational systems

The last column contains the right-hand side. Each source-paid
matrix edit therefore prints the augmented matrix of the matching
semantic operation on both coefficients and right-hand sides.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

variable {m n : ℕ}

/-- On the rows of the augmented matrix `[A | b]`, the row addition program returns the augmented
    matrix of `A` and `b` after adding `scalar` times row `source` to row `target`. -/
theorem rationalMatrixAddRowProgram_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (target source : Fin m) (scalar : ℚ) :
    rationalMatrixAddRowProgram.run
        (((scalar, source.val), target.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalAddRowMatrix A target source scalar)
          (rationalAddRowRHS b target source scalar) row) := by
  rw [rationalMatrixAddRowProgram_finite]
  simp only [← rationalAugmentedMatrix_add]

/-- On the rows of the augmented matrix `[A | b]`, the row scaling program returns the augmented
    matrix of `A` and `b` after multiplying row `target` by `scalar`. -/
theorem rationalMatrixScaleRowProgram_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (target : Fin m) (scalar : ℚ) :
    rationalMatrixScaleRowProgram.run
        ((scalar, target.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalScaleRowMatrix A target scalar)
          (rationalScaleRowRHS b target scalar) row) := by
  rw [rationalMatrixScaleRowProgram_finite]
  simp only [← rationalAugmentedMatrix_scale]

/-- On the rows of an augmented matrix, the row swap program gives the augmented matrix of the
    row-swapped system. -/
theorem rationalMatrixSwapRowsProgram_augmented
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (first second : Fin m) :
    rationalMatrixSwapRowsProgram.run
        ((first.val, second.val),
          List.ofFn fun row : Fin m =>
            List.ofFn (rationalAugmentedMatrix A b row)) =
      List.ofFn fun row : Fin m =>
        List.ofFn (rationalAugmentedMatrix
          (rationalSwapRowsMatrix A first second)
          (rationalSwapRowsRHS b first second) row) := by
  rw [rationalMatrixSwapRowsProgram_finite]
  simp only [← rationalAugmentedMatrix_swap]

end SymPlGH.Bridge
