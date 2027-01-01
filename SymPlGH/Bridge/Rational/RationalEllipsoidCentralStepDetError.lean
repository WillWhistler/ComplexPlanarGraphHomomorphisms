module

public import SymPlGH.Core.Matrix.MatrixDeterminantPerturbation
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepMatrixError

/-!
# Determinant error of the printed central-cut matrix

The physical dyadic floor bounds every entry of the printed shape.
The finite determinant perturbation estimate turns that coordinate
error into a determinant error under a supplied raw-entry bound.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The determinant of the physical rounded shape differs from the
exact rational rank-one shape by a finite, explicit grid bound. -/
theorem rationalEllipsoidCentralStepProgram_shape_det_error
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (rawBound : ℝ)
    (hrawBound : 0 ≤ rawBound)
    (hraw :
      let image := shape.mulVec normal
      let quadratic : ℚ :=
        ∑ index : Fin n,
          normal index * image index
      let dimension : ℚ := n
      let factor : ℚ :=
        (2 * dimension ^ 2 + 3) /
          (2 * dimension ^ 2)
      ∀ row column : Fin n,
        |((factor *
          (shape row column -
            2 / ((dimension + 1) * quadratic) *
              image row * image column) : ℚ) : ℝ)| ≤
          rawBound) :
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
    |raw.det - printed.det| ≤
      (n.factorial : ℝ) * n *
        (1 / (2 : ℝ) ^ roundPrecision.length) *
          (1 + rawBound +
            1 / (2 : ℝ) ^ roundPrecision.length) ^ n := by
  dsimp only at hraw ⊢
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
  let delta : ℝ :=
    1 / (2 : ℝ) ^ roundPrecision.length
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    positivity
  have hentry :
      ∀ row column : Fin n,
        |raw row column - printed row column| ≤
          delta := by
    intro row column
    have h :=
      rationalEllipsoidCentralStepProgram_shape_error_real
        center shape normal sqrtPrecision roundPrecision
        row column
    change
      0 ≤ raw row column - printed row column ∧
        raw row column - printed row column < delta at h
    rw [abs_of_nonneg h.1]
    exact h.2.le
  change
    |raw.det - printed.det| ≤
      (n.factorial : ℝ) * n * delta *
        (1 + rawBound + delta) ^ n
  exact matrix_abs_det_sub_det_le_of_first_bound
    raw printed rawBound delta hrawBound hdelta
    (by simpa only [raw, factor, dimension,
          quadratic, image] using hraw)
    hentry

end SymPlGH.Bridge
