module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepFinite
public import SymPlGH.Core.Matrix.MatrixEntrywiseQuadraticBound

/-!
# Quadratic error of the printed central-cut shape matrix

The physical coordinate rounding theorem feeds a finite matrix bound:
every quadratic form changes by at most the dimension times one grid
step times the squared Euclidean norm of its argument.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The complete printed shape's quadratic-form error against its
unrounded rational rank-one expression is bounded by `n·2⁻ᵖ` times
the squared two-norm. -/
theorem rationalEllipsoidCentralStepProgram_shape_quadratic_error
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (vector : Fin n → ℝ) :
    let image := shape.mulVec normal
    let quadratic : ℚ :=
      ∑ index : Fin n,
        normal index * image index
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column) : ℚ) : ℝ)
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        (((rationalEllipsoidCentralStepProgram.run
          ((List.ofFn center,
              List.ofFn fun i : Fin n =>
                List.ofFn (shape i)),
            (List.ofFn normal,
              (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
    |∑ row : Fin n,
      ∑ column : Fin n,
        vector row *
          (raw row column - printed row column) *
          vector column| ≤
      n * (1 / (2 : ℝ) ^ roundPrecision.length) *
        (∑ index : Fin n, vector index ^ 2) := by
  dsimp only
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ index : Fin n,
      normal index * image index
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let raw : Matrix (Fin n) (Fin n) ℝ :=
    fun row column =>
      ((factor *
        (shape row column -
          2 / ((dimension + 1) * quadratic) *
            image row * image column) : ℚ) : ℝ)
  let printed : Matrix (Fin n) (Fin n) ℝ :=
    fun row column =>
      (((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ)
  have hentry :
      ∀ row column : Fin n,
        |raw row column - printed row column| ≤
          1 / (2 : ℝ) ^ roundPrecision.length := by
    intro row column
    have h :=
      rationalEllipsoidCentralStepProgram_shape_error_real
        center shape normal sqrtPrecision roundPrecision
        row column
    change
      0 ≤ raw row column - printed row column ∧
        raw row column - printed row column <
          1 / (2 : ℝ) ^ roundPrecision.length at h
    rw [abs_of_nonneg h.1]
    exact h.2.le
  change
    |∑ row : Fin n,
      ∑ column : Fin n,
        vector row *
          (raw row column - printed row column) *
          vector column| ≤
      n * (1 / (2 : ℝ) ^ roundPrecision.length) *
        (∑ index : Fin n, vector index ^ 2)
  exact matrix_quadratic_abs_le_dimension
    (raw - printed) vector
    (1 / (2 : ℝ) ^ roundPrecision.length)
    (by positivity)
    (by intro row column
        simpa using hentry row column)

end SymPlGH.Bridge
