module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepMatrixError

/-!
# Symmetry and conditional positivity of the printed ellipsoid shape

The physical rank-one update and coordinate rounding preserve symmetry.
An explicit lower quadratic margin for the unrounded update then
survives rounding whenever it exceeds the dimension times one grid step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- A symmetric rational input shape yields a symmetric, hence
Hermitian, real printed shape after the complete central-cut step. -/
theorem rationalEllipsoidCentralStepProgram_shape_isHermitian
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hshape : shape.IsHermitian) :
    Matrix.IsHermitian
      (fun row column : Fin n =>
        ((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]!) := by
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ index : Fin n,
      normal index * image index
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let printed : Matrix (Fin n) (Fin n) ℚ :=
    fun row column =>
      ((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]!
  have hformula (row column : Fin n) :
      printed row column =
        rationalDyadicFloorProgram.run
          (factor *
            (shape row column -
              2 / ((dimension + 1) * quadratic) *
                image row * image column),
            roundPrecision) := by
    dsimp [printed, factor, dimension,
      quadratic, image]
    rw [rationalEllipsoidCentralStepProgram_finite]
    simp
  change printed.IsHermitian
  apply Matrix.IsHermitian.ext
  intro row column
  simp only [star_trivial]
  rw [hformula column row, hformula row column]
  have hsymmetric :
      shape column row = shape row column := by
    simpa using hshape.apply row column
  rw [hsymmetric]
  congr 1
  ring_nf

/-- If the exact rational rank-one update has a real quadratic lower
margin greater than `n·2⁻ᵖ`, the source-paid rounded shape remains
positive definite. -/
theorem rationalEllipsoidCentralStepProgram_shape_posDef_of_margin
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hshape : shape.IsHermitian)
    (margin : ℝ)
    (hgap :
      n * (1 / (2 : ℝ) ^ roundPrecision.length) <
        margin)
    (hmargin :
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
      ∀ vector : Fin n → ℝ,
        margin * (∑ index : Fin n,
          vector index ^ 2) ≤
            star vector ⬝ᵥ (raw *ᵥ vector)) :
    Matrix.PosDef
      (fun row column : Fin n =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)) := by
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
  let printedQ : Matrix (Fin n) (Fin n) ℚ :=
    fun row column =>
      ((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]!
  let printed : Matrix (Fin n) (Fin n) ℝ :=
    fun row column => (printedQ row column : ℝ)
  have hprintedQ : printedQ.IsHermitian :=
    rationalEllipsoidCentralStepProgram_shape_isHermitian
      center shape normal sqrtPrecision roundPrecision
      hshape
  have hprinted : printed.IsHermitian := by
    exact hprintedQ.map (Rat.castHom ℝ)
      (by intro value; simp)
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
  change printed.PosDef
  exact matrix_posDef_of_entrywise_margin
    raw printed
    (1 / (2 : ℝ) ^ roundPrecision.length)
    margin hprinted (by positivity)
    hgap hmargin hentry

end SymPlGH.Bridge
