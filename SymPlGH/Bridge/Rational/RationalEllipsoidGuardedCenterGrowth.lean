module

public import SymPlGH.Core.Matrix.MatrixImageSqrtBound
public import SymPlGH.Bridge.Rational.RationalDyadicSqrtGuardBound
public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepFinite
public import SymPlGH.Bridge.Rational.RationalDyadicFloorFinite
public import SymPlGH.Bridge.Rational.RationalMatrixRankOnePositive
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram

/-!
# Center-coordinate growth of a guarded central cut

The computed reciprocal bracket is within a factor of two of the
exact reciprocal root. Weighted matrix Cauchy–Schwarz then bounds
each displacement without any size condition on the cut normal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

/-- One printed center coordinate grows by at most `2M+1` when
the input positive-definite shape has entry bound `M≥1`. -/
theorem rationalEllipsoidCentralStepProgram_center_entry_abs_le
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hprecision :
      Nat.size
        (∑ i : Fin n,
          normal i *
            (shape.mulVec normal) i).den + 1 ≤
        sqrtPrecision.length)
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M)
    (index : Fin n) :
    let printed : ℝ :=
      ((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun row : Fin n =>
              List.ofFn (shape row)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).1[index.val]! : ℚ)
    |printed| ≤ |(center index : ℝ)| + 2 * M + 1 := by
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ i : Fin n, normal i * image i
  let reciprocal : ℚ :=
    rationalDyadicSqrtReciprocalProgram.run
      (quadratic, sqrtPrecision)
  let raw : ℚ :=
    center index - reciprocal / (n + 1 : ℚ) * image index
  let printed : ℚ :=
    (rationalEllipsoidCentralStepProgram.run
      ((List.ofFn center,
          List.ofFn fun row : Fin n =>
            List.ofFn (shape row)),
        (List.ofFn normal,
          (sqrtPrecision, roundPrecision)))).1[index.val]!
  have hquadratic : 0 < quadratic := by
    change
      0 < ∑ i : Fin n,
        normal i * (shape.mulVec normal) i
    rw [← rationalQuadraticFormProgram_finite]
    exact rationalQuadraticFormProgram_pos
      shape normal hshape hnormal
  let A : Matrix (Fin n) (Fin n) ℝ :=
    fun row column => (shape row column : ℝ)
  let c : Fin n → ℝ :=
    fun i => (normal i : ℝ)
  have hcastQ :
      (quadratic : ℝ) =
        c ⬝ᵥ (A *ᵥ c) := by
    simp [quadratic, image, A, c,
      dotProduct, Matrix.mulVec,
      Rat.cast_sum, Rat.cast_mul]
  have hroot :
      Real.sqrt (quadratic : ℝ) =
        Real.sqrt (c ⬝ᵥ (A *ᵥ c)) :=
    congrArg Real.sqrt hcastQ
  have hguard :=
    rationalDyadicSqrtReciprocalProgram_mul_sqrt_le_two
      quadratic sqrtPrecision hquadratic hprecision
  dsimp only at hguard
  rw [hroot] at hguard
  have hnormalReal : c ≠ 0 :=
    rationalColumn_real_ne_zero normal hnormal
  have hdisplacement :=
    matrix_posDef_guarded_image_abs_le
      A hshape c hnormalReal M hM
      (by simpa [A] using hentry)
      (reciprocal : ℝ) hguard index
  have hcastImage :
      (image index : ℝ) = (A *ᵥ c) index := by
    simp [image, A, c, Matrix.mulVec,
      dotProduct, Rat.cast_sum, Rat.cast_mul]
  rw [← hcastImage] at hdisplacement
  have hdivision :
      |((reciprocal / (n + 1 : ℚ) *
          image index : ℚ) : ℝ)| ≤
        |(reciprocal : ℝ) *
          (image index : ℝ)| := by
    have hden : (1 : ℝ) ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.le_add_left 1 n
    push_cast
    rw [abs_mul, abs_div, abs_mul]
    rw [abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ n + 1)]
    have hratio :
        |(reciprocal : ℝ)| / (n + 1 : ℝ) ≤
          |(reciprocal : ℝ)| := by
      exact (div_le_iff₀ (by linarith)).2
        (le_mul_of_one_le_right
          (abs_nonneg _) hden)
    exact mul_le_mul_of_nonneg_right
      hratio (abs_nonneg _)
  have hraw :
      |(raw : ℝ)| ≤
        |(center index : ℝ)| + 2 * M := by
    dsimp [raw]
    rw [Rat.cast_sub]
    calc
      _ ≤ |(center index : ℝ)| +
          |((reciprocal / (n + 1 : ℚ) *
            image index : ℚ) : ℝ)| :=
        abs_sub _ _
      _ ≤ |(center index : ℝ)| +
          |(reciprocal : ℝ) *
            (image index : ℝ)| :=
        add_le_add_right hdivision _
      _ ≤ |(center index : ℝ)| + 2 * M :=
        add_le_add_right hdisplacement _
  have hprinted :
      printed =
        rationalDyadicFloorProgram.run
          (raw, roundPrecision) := by
    dsimp [printed, raw, reciprocal,
      quadratic, image]
    rw [rationalEllipsoidCentralStepProgram_finite]
    simp
  have hround :=
    rationalDyadicFloorProgram_error_real
      raw roundPrecision
  have hstep :
      (1 : ℝ) / 2 ^ roundPrecision.length ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    have hpow :
        (1 : ℝ) ≤ 2 ^ roundPrecision.length :=
      one_le_pow₀ (by norm_num)
    nlinarith
  change |(printed : ℝ)| ≤
    |(center index : ℝ)| + 2 * M + 1
  rw [hprinted]
  have htriangle :
      |(rationalDyadicFloorProgram.run
          (raw, roundPrecision) : ℝ)| ≤
        |(raw : ℝ)| +
          |(raw : ℝ) -
            (rationalDyadicFloorProgram.run
              (raw, roundPrecision) : ℝ)| := by
    calc
      _ = |(raw : ℝ) -
          ((raw : ℝ) -
            (rationalDyadicFloorProgram.run
              (raw, roundPrecision) : ℝ))| := by
        congr 1
        ring
      _ ≤ _ := abs_sub _ _
  have herr :
      |(raw : ℝ) -
        (rationalDyadicFloorProgram.run
          (raw, roundPrecision) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg hround.1]
    exact hround.2.le.trans hstep
  linarith

/-- The guarded machine computes the inner precision needed for the
center-coordinate bound from the physical quadratic denominator. -/
theorem rationalEllipsoidGuardedStepProgram_center_entry_abs_le
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (M : ℝ) (hM : 1 ≤ M)
    (hentry : ∀ row column : Fin n,
      |(shape row column : ℝ)| ≤ M)
    (index : Fin n) :
    let printed : ℝ :=
      ((rationalEllipsoidGuardedStepProgram.run
        ((List.ofFn center,
            List.ofFn fun row : Fin n =>
              List.ofFn (shape row)),
          (List.ofFn normal, completed))).1[index.val]! : ℚ)
    |printed| ≤ |(center index : ℝ)| + 2 * M + 1 := by
  rw [rationalEllipsoidGuardedStepProgram_run,
    rationalQuadraticFormProgram_finite]
  apply rationalEllipsoidCentralStepProgram_center_entry_abs_le
    center shape normal
    (rationalSqrtContainmentPrecisionProgram.run
      (∑ i : Fin n,
        normal i * (shape.mulVec normal) i))
    (rationalEllipsoidDeterminantPrecisionProgram.run
      (List.ofFn center, completed))
    hshape hnormal
  · rw [rationalSqrtContainmentPrecisionProgram_length]
    omega
  · exact hM
  · exact hentry

end SymPlGH.Bridge
