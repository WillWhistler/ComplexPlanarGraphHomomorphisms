module

public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Bridge.Rational.RationalMatrixRankOneFinite
public import SymPlGH.Bridge.Rational.RationalDyadicMatrixFloorFinite
public import SymPlGH.Bridge.Rational.RationalDyadicSqrtFinite

/-!
# Typed readout of the source-paid central ellipsoid step

This identifies every printed coordinate with the published rank-one
central-cut formula followed by dyadic rounding. Geometric containment
and positive definiteness of the rounded shape are separate theorems.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private theorem rationalMatrixAxpy_outer_finite
    {n : ℕ} (scalar : ℚ)
    (column : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ) :
    rationalMatrixAxpyProgram.run
        ((scalar,
            List.ofFn fun row : Fin n =>
              List.ofFn fun index : Fin n =>
                column row * column index),
          List.ofFn fun row : Fin n =>
            List.ofFn (shape row)) =
      List.ofFn fun row : Fin n =>
        List.ofFn fun index : Fin n =>
          shape row index +
            scalar * (column row * column index) := by
  simpa using
    (rationalMatrixAxpyProgram_finite
      scalar
      (fun row index => column row * column index)
      shape)

private theorem rationalMatrixScale_finite_fun
    {n : ℕ} (scalar : ℚ)
    (A : Fin n → Fin n → ℚ) :
    rationalMatrixScaleProgram.run
        (scalar,
          List.ofFn fun row : Fin n =>
            List.ofFn fun index : Fin n => A row index) =
      List.ofFn fun row : Fin n =>
        List.ofFn fun index : Fin n =>
          scalar * A row index :=
  rationalMatrixScaleProgram_finite scalar A

private theorem rationalDyadicMatrixFloor_finite_fun
    {n : ℕ} (A : Fin n → Fin n → ℚ)
    (precision : List ℕ) :
    rationalDyadicMatrixFloorProgram.run
        (List.ofFn fun row : Fin n =>
          List.ofFn fun index : Fin n =>
            A row index, precision) =
      List.ofFn fun row : Fin n =>
        List.ofFn fun index : Fin n =>
          rationalDyadicFloorProgram.run
            (A row index, precision) :=
  rationalDyadicMatrixFloorProgram_finite A precision

/-- For finite, canonically ordered inputs, the source-paid step prints
the central-cut formulas coordinatewise before the final dyadic floor.
The two precision lists remain explicit. -/
theorem rationalEllipsoidCentralStepProgram_finite
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ) :
    let image := shape.mulVec normal
    let quadratic : ℚ :=
      ∑ index : Fin n, normal index * image index
    let reciprocal :=
      rationalDyadicSqrtReciprocalProgram.run
        (quadratic, sqrtPrecision)
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun row : Fin n =>
              List.ofFn (shape row)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision))) =
      (List.ofFn fun index : Fin n =>
        rationalDyadicFloorProgram.run
          (center index -
            reciprocal / (dimension + 1) * image index,
            roundPrecision),
       List.ofFn fun row : Fin n =>
         List.ofFn fun column : Fin n =>
           rationalDyadicFloorProgram.run
             (factor *
               (shape row column -
                 2 / ((dimension + 1) * quadratic) *
                   image row * image column),
               roundPrecision)) := by
  dsimp only
  rw [rationalEllipsoidCentralStepProgram_run]
  simp only [rationalMatrixVectorProgram_finite,
    rationalDotProductProgram_finite]
  rw [rationalListAxpyProgram_ofFn,
    rationalDyadicRowFloorProgram_finite]
  simp only [List.length_ofFn]
  rw [rationalOuterProductProgram_finite]
  rw [rationalMatrixAxpy_outer_finite]
  rw [rationalMatrixScale_finite_fun,
    rationalDyadicMatrixFloor_finite_fun]
  congr 1
  · apply List.ofFn_inj.mpr
    funext index
    congr 1
    ring_nf
  · apply List.ofFn_inj.mpr
    funext row
    apply List.ofFn_inj.mpr
    funext column
    congr 1
    ring_nf

/-- With inner precision one bit beyond the positive quadratic
denominator size, each printed center coordinate differs from the
exact central displacement by a bounded reciprocal error plus one
outer dyadic grid step. -/
theorem rationalEllipsoidCentralStepProgram_center_error
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (index : Fin n)
    (hquadratic :
      0 < ∑ i : Fin n,
        normal i * (shape.mulVec normal) i)
    (hprecision :
      Nat.size
        (∑ i : Fin n,
          normal i * (shape.mulVec normal) i).den + 1 ≤
        sqrtPrecision.length) :
    let image := shape.mulVec normal
    let quadratic : ℚ :=
      ∑ i : Fin n, normal i * image i
    let printed :=
      (rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun row : Fin n =>
              List.ofFn (shape row)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).1[index.val]!
    let displacement : ℝ :=
      (image index : ℝ) / (n + 1 : ℝ)
    let exact : ℝ :=
      (center index : ℝ) -
        displacement / Real.sqrt (quadratic : ℝ)
    |(printed : ℝ) - exact| <
      1 / (2 : ℝ) ^ roundPrecision.length +
        |displacement| *
          (2 * (1 / (2 : ℝ) ^ sqrtPrecision.length) /
            (quadratic : ℝ)) := by
  dsimp only
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ i : Fin n, normal i * image i
  let reciprocal :=
    rationalDyadicSqrtReciprocalProgram.run
      (quadratic, sqrtPrecision)
  let raw : ℚ :=
    center index -
      reciprocal / (n + 1 : ℚ) * image index
  let printed :=
    (rationalEllipsoidCentralStepProgram.run
      ((List.ofFn center,
          List.ofFn fun row : Fin n =>
            List.ofFn (shape row)),
        (List.ofFn normal,
          (sqrtPrecision, roundPrecision)))).1[index.val]!
  let displacement : ℝ :=
    (image index : ℝ) / (n + 1 : ℝ)
  let exact : ℝ :=
    (center index : ℝ) -
      displacement / Real.sqrt (quadratic : ℝ)
  have hprint :
      printed =
        rationalDyadicFloorProgram.run
          (raw, roundPrecision) := by
    dsimp [printed, raw, reciprocal,
      image, quadratic]
    rw [rationalEllipsoidCentralStepProgram_finite]
    simp
  have hround :=
    rationalDyadicFloorProgram_error_real
      raw roundPrecision
  have hroundAbs :
      |(printed : ℝ) - (raw : ℝ)| <
        1 / (2 : ℝ) ^ roundPrecision.length := by
    rw [hprint, abs_sub_comm,
      abs_of_nonneg hround.1]
    exact hround.2
  have hscaled :=
    rationalDyadicSqrtReciprocalProgram_scaled_error
      quadratic sqrtPrecision hquadratic hprecision
      displacement
  have hrawCast :
      (raw : ℝ) =
        (center index : ℝ) -
          displacement * (reciprocal : ℝ) := by
    dsimp [raw, displacement]
    push_cast
    ring
  have hraw :
      |(raw : ℝ) - exact| ≤
        |displacement| *
          (2 * (1 / (2 : ℝ) ^ sqrtPrecision.length) /
            (quadratic : ℝ)) := by
    have hdiff :
        (raw : ℝ) - exact =
          -(displacement * (reciprocal : ℝ) -
              displacement /
                Real.sqrt (quadratic : ℝ)) := by
      rw [hrawCast]
      dsimp [exact]
      ring
    rw [hdiff, abs_neg]
    exact hscaled
  calc
    |(printed : ℝ) - exact| =
        |((printed : ℝ) - (raw : ℝ)) +
          ((raw : ℝ) - exact)| := by
      congr 1
      ring
    _ ≤ |(printed : ℝ) - (raw : ℝ)| +
          |(raw : ℝ) - exact| :=
      abs_add_le _ _
    _ < 1 / (2 : ℝ) ^ roundPrecision.length +
          |displacement| *
            (2 * (1 / (2 : ℝ) ^ sqrtPrecision.length) /
              (quadratic : ℝ)) :=
      add_lt_add_of_lt_of_le hroundAbs hraw

/-- Each printed shape entry lies below the corresponding exact
rational rank-one update and differs by less than one outer dyadic
grid step. -/
theorem rationalEllipsoidCentralStepProgram_shape_error_real
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (sqrtPrecision roundPrecision : List ℕ)
    (row column : Fin n) :
    let image := shape.mulVec normal
    let quadratic : ℚ :=
      ∑ index : Fin n, normal index * image index
    let dimension : ℚ := n
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    let raw : ℚ :=
      factor *
        (shape row column -
          2 / ((dimension + 1) * quadratic) *
            image row * image column)
    let printed :=
      ((rationalEllipsoidCentralStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal,
            (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]!
    0 ≤ (raw : ℝ) - (printed : ℝ) ∧
      (raw : ℝ) - (printed : ℝ) <
        1 / (2 : ℝ) ^ roundPrecision.length := by
  dsimp only
  let image := shape.mulVec normal
  let quadratic : ℚ :=
    ∑ index : Fin n, normal index * image index
  let dimension : ℚ := n
  let factor : ℚ :=
    (2 * dimension ^ 2 + 3) /
      (2 * dimension ^ 2)
  let raw : ℚ :=
    factor *
      (shape row column -
        2 / ((dimension + 1) * quadratic) *
          image row * image column)
  let printed :=
    ((rationalEllipsoidCentralStepProgram.run
      ((List.ofFn center,
          List.ofFn fun i : Fin n =>
            List.ofFn (shape i)),
        (List.ofFn normal,
          (sqrtPrecision, roundPrecision)))).2[row.val]!)[column.val]!
  have hprint :
      printed =
        rationalDyadicFloorProgram.run
          (raw, roundPrecision) := by
    dsimp [printed, raw, factor,
      dimension, quadratic, image]
    rw [rationalEllipsoidCentralStepProgram_finite]
    simp
  change
    0 ≤ (raw : ℝ) - (printed : ℝ) ∧
      (raw : ℝ) - (printed : ℝ) <
        1 / (2 : ℝ) ^ roundPrecision.length
  rw [hprint]
  exact rationalDyadicFloorProgram_error_real
    raw roundPrecision

end SymPlGH.Bridge
