module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepPositive
public import SymPlGH.Bridge.Rational.RationalMatrixRankOnePositive
public import SymPlGH.Core.Matrix.MatrixRankOneMargin

/-!
# Quadratic margin of the rational central-cut shape

The exact rational matrix printed before dyadic rounding is the real
rank-one update of the input matrix. A supplied input margin therefore
controls the physical rounded output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- Casting the exact rational central-cut shape to the reals yields
the rank-one matrix used in the quadratic-margin theorem. -/
theorem rationalEllipsoidCentralStep_raw_eq_rankOne
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ) :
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
    raw =
      matrixRankOneShape
        (fun row column : Fin n => (shape row column : ℝ))
        (fun index : Fin n => (normal index : ℝ))
        (2 / ((n : ℝ) + 1))
        ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) := by
  dsimp only
  ext row column
  simp [matrixRankOneShape, Matrix.mulVec, dotProduct,
    Rat.cast_sum, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_add, Rat.cast_pow,
    div_eq_mul_inv, _root_.mul_inv_rev]
  ring_nf
  simp

/-- An input positive-definite real shape with quadratic lower margin
gives the exact unrounded central update an explicit lower margin. -/
theorem rationalEllipsoidCentralStep_raw_margin
    {n : ℕ} (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (margin : ℝ)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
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
    (((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
        (1 - 2 / ((n : ℝ) + 1)) *
        margin) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
      star vector ⬝ᵥ (raw *ᵥ vector) := by
  dsimp only
  let A : Matrix (Fin n) (Fin n) ℝ :=
    fun row column => (shape row column : ℝ)
  let c : Fin n → ℝ :=
    fun index => (normal index : ℝ)
  let coefficient : ℝ := 2 / ((n : ℝ) + 1)
  let factor : ℝ :=
    (2 * (n : ℝ) ^ 2 + 3) /
      (2 * (n : ℝ) ^ 2)
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpositive : (0 : ℝ) < n := by linarith
  have hcoefficient₀ : 0 ≤ coefficient := by
    dsimp [coefficient]
    positivity
  have hcoefficient₁ : coefficient ≤ 1 := by
    dsimp [coefficient]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    linarith
  have hfactor : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hnormal' : c ≠ 0 :=
    rationalColumn_real_ne_zero normal hnormal
  have hraw :=
    matrixRankOneShape_margin A c coefficient factor margin
      hshape hnormal' hcoefficient₀ hcoefficient₁
      hfactor (by simpa [A] using hmargin) vector
  rw [rationalEllipsoidCentralStep_raw_eq_rankOne shape normal]
  simpa only [A, c, coefficient, factor, star_trivial] using hraw

/-- The physical rounded shape remains positive definite when the
outer dyadic grid is finer than the explicit margin inherited from
the positive-definite input shape. -/
theorem rationalEllipsoidCentralStepProgram_shape_posDef_of_input_margin
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (margin : ℝ)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
    (hgap :
      n * (1 / (2 : ℝ) ^ roundPrecision.length) <
        ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
          (1 - 2 / ((n : ℝ) + 1)) *
          margin) :
    Matrix.PosDef
      (fun row column : Fin n =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)) := by
  have hshapeQ : shape.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro row column
    have hreal := hshape.1.apply row column
    simp only [star_trivial] at hreal ⊢
    exact_mod_cast hreal
  exact rationalEllipsoidCentralStepProgram_shape_posDef_of_margin
    center shape normal sqrtPrecision roundPrecision
    hshapeQ _ hgap
    (by
        dsimp only
        intro vector
        exact rationalEllipsoidCentralStep_raw_margin
          shape normal hn hshape hnormal
          margin hmargin vector)

/-- One physical rounded central cut inherits an explicit quantitative
quadratic margin. This inequality is the state invariant needed before
the next positive-definite cut. -/
theorem rationalEllipsoidCentralStepProgram_shape_printed_margin
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (margin : ℝ)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
    (vector : Fin n → ℝ) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    (((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
        (1 - 2 / ((n : ℝ) + 1)) *
        margin -
      n * (1 / (2 : ℝ) ^ roundPrecision.length)) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
      star vector ⬝ᵥ (printed *ᵥ vector) := by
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
      ((((rationalEllipsoidCentralStepProgram.run
      ((List.ofFn center,
          List.ofFn fun i : Fin n =>
            List.ofFn (shape i)),
        (List.ofFn normal,
          (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)
  have hraw : ∀ v : Fin n → ℝ,
      (((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
        (1 - 2 / ((n : ℝ) + 1)) *
        margin) *
          (∑ index : Fin n,
            v index ^ 2) ≤
        star v ⬝ᵥ (raw *ᵥ v) := by
    intro v
    exact rationalEllipsoidCentralStep_raw_margin
      shape normal hn hshape hnormal margin hmargin v
  have hentry : ∀ row column : Fin n,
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
  exact matrix_quadratic_margin_of_entrywise
    raw printed
    (1 / (2 : ℝ) ^ roundPrecision.length)
    (((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
        (1 - 2 / ((n : ℝ) + 1)) *
        margin)
    (by positivity) hraw hentry vector

/-- A convenient outer-grid criterion: one third of a positive input
quadratic margin suffices for every central-cut dimension at least two. -/
theorem rationalEllipsoidCentralStepProgram_shape_posDef_of_third_margin
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (margin : ℝ)
    (hmarginPositive : 0 < margin)
    (hmargin : ∀ vector : Fin n → ℝ,
      margin *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector))
    (hgrid :
      n * (1 / (2 : ℝ) ^ roundPrecision.length) <
        margin / 3) :
    Matrix.PosDef
      (fun row column : Fin n =>
        ((((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]! : ℚ) : ℝ)) := by
  have hfactor :=
    matrix_central_cut_factor_ge_one_third n hn
  have hmarginScale :
      margin / 3 ≤
        ((2 * (n : ℝ) ^ 2 + 3) /
          (2 * (n : ℝ) ^ 2)) *
          (1 - 2 / ((n : ℝ) + 1)) *
          margin := by
    calc
      margin / 3 = (1 / 3 : ℝ) * margin := by ring
      _ ≤
          (((2 * (n : ℝ) ^ 2 + 3) /
            (2 * (n : ℝ) ^ 2)) *
            (1 - 2 / ((n : ℝ) + 1))) *
            margin :=
        mul_le_mul_of_nonneg_right hfactor
          hmarginPositive.le
      _ = _ := by ring
  exact rationalEllipsoidCentralStepProgram_shape_posDef_of_input_margin
    center shape normal sqrtPrecision roundPrecision
    hn hshape hnormal margin hmargin
    (lt_of_lt_of_le hgrid hmarginScale)

end SymPlGH.Bridge
