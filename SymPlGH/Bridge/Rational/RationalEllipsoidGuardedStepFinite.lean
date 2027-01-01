module

public import SymPlGH.Bridge.Rational.RationalEllipsoidCentralStepPrecision
public import SymPlGH.Bridge.Rational.RationalDyadicSqrtFinite
public import SymPlGH.Bridge.Rational.RationalMatrixRankOnePositive
public import SymPlGH.Core.EllipsoidDeterminantPrecisionSchedule
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram

/-!
# Fully source-paid central-cut guard and shape invariant

The costed step computes its own inner and outer precision lists. The
positive-definite input and nonzero cut make the printed reciprocal
square-root argument positive. The same step retains the next
quadratic margin.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core
open Matrix
open scoped Classical BigOperators

/-- The fully source-paid inner guard prints a strictly positive
reciprocal square-root value at a positive-definite cut. -/
theorem rationalEllipsoidGuardedStepProgram_reciprocal_pos
    {n : ℕ}
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0) :
    let quadratic :=
      rationalQuadraticFormProgram.run
        (List.ofFn fun row : Fin n =>
          List.ofFn (shape row),
          List.ofFn normal)
    let precision :=
      rationalSqrtContainmentPrecisionProgram.run
        quadratic
    0 <
      rationalDyadicSqrtReciprocalProgram.run
        (quadratic, precision) := by
  dsimp only
  let quadratic :=
    rationalQuadraticFormProgram.run
      (List.ofFn fun row : Fin n =>
        List.ofFn (shape row),
        List.ofFn normal)
  let precision :=
    rationalSqrtContainmentPrecisionProgram.run
      quadratic
  have hquadratic : 0 < quadratic :=
    rationalQuadraticFormProgram_pos
      shape normal hshape hnormal
  have hprecision :
      Nat.size quadratic.den ≤ precision.length := by
    rw [rationalSqrtContainmentPrecisionProgram_length]
    omega
  have hlower :=
    rationalDyadicSqrtProgram_pos_of_den_size
      quadratic precision hquadratic hprecision
  rw [rationalDyadicSqrtReciprocalProgram_run]
  exact div_pos (by norm_num) hlower

/-- The fully source-paid step preserves the next explicit shape
margin and positive definiteness. -/
theorem rationalEllipsoidGuardedStepProgram_shape_invariant
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (hn : 2 ≤ n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ index : Fin n,
      normal index ≠ 0)
    (hmargin : ∀ vector : Fin n → ℝ,
      (1 / (6 : ℝ) ^ completed.length) *
          (∑ index : Fin n,
            vector index ^ 2) ≤
        star vector ⬝ᵥ
          ((fun row column : Fin n =>
            (shape row column : ℝ)) *ᵥ vector)) :
    let printed : Matrix (Fin n) (Fin n) ℝ :=
      fun row column =>
        ((((rationalEllipsoidGuardedStepProgram.run
        ((List.ofFn center,
            List.ofFn fun i : Fin n =>
              List.ofFn (shape i)),
          (List.ofFn normal, completed))).2[row.val]!)[column.val]! : ℚ) : ℝ)
    printed.PosDef ∧
      ∀ vector : Fin n → ℝ,
        (1 / (6 : ℝ) ^ (completed.length + 1)) *
            (∑ index : Fin n,
              vector index ^ 2) ≤
          star vector ⬝ᵥ (printed *ᵥ vector) := by
  dsimp only
  rw [rationalEllipsoidGuardedStepProgram_run]
  have hprecision :
      Nat.size n + 3 * (completed.length + 1) ≤
        (rationalEllipsoidDeterminantPrecisionProgram.run
          (List.ofFn center, completed)).length := by
    rw [rationalEllipsoidDeterminantPrecisionProgram_run,
      List.length_replicate, List.length_ofFn]
    exact ellipsoid_margin_precision_le_det_schedule
      n completed.length
  exact
    rationalEllipsoidCentralStepProgram_shape_step_invariant
      center shape normal
      (rationalSqrtContainmentPrecisionProgram.run
        (rationalQuadraticFormProgram.run
          (List.ofFn fun row : Fin n =>
            List.ofFn (shape row),
            List.ofFn normal)))
      (rationalEllipsoidDeterminantPrecisionProgram.run
        (List.ofFn center, completed))
      completed.length hn hshape hnormal hmargin hprecision

/-- With the computed inner and outer precision lists, every printed
center coordinate has the explicit reciprocal-root and rounding
error bound. -/
theorem rationalEllipsoidGuardedStepProgram_center_error
    {n : ℕ} (center : Fin n → ℚ)
    (shape : Matrix (Fin n) (Fin n) ℚ)
    (normal : Fin n → ℚ)
    (completed : List Unit)
    (index : Fin n)
    (hshape :
      Matrix.PosDef
        (fun row column : Fin n =>
          (shape row column : ℝ)))
    (hnormal : ∃ i : Fin n, normal i ≠ 0) :
    let image := shape.mulVec normal
    let quadratic : ℚ :=
      ∑ i : Fin n, normal i * image i
    let inner :=
      rationalSqrtContainmentPrecisionProgram.run
        quadratic
    let outer :=
      rationalEllipsoidDeterminantPrecisionProgram.run
        (List.ofFn center, completed)
    let printed :=
      (rationalEllipsoidGuardedStepProgram.run
        ((List.ofFn center,
            List.ofFn fun row : Fin n =>
              List.ofFn (shape row)),
          (List.ofFn normal, completed))).1[index.val]!
    let displacement : ℝ :=
      (image index : ℝ) / (n + 1 : ℝ)
    let exact : ℝ :=
      (center index : ℝ) -
        displacement / Real.sqrt (quadratic : ℝ)
    |(printed : ℝ) - exact| <
      1 / (2 : ℝ) ^ outer.length +
        |displacement| *
          (2 * (1 / (2 : ℝ) ^ inner.length) /
            (quadratic : ℝ)) := by
  dsimp only
  let quadratic : ℚ :=
    ∑ i : Fin n,
      normal i * (shape.mulVec normal) i
  let inner :=
    rationalSqrtContainmentPrecisionProgram.run
      quadratic
  let outer :=
    rationalEllipsoidDeterminantPrecisionProgram.run
      (List.ofFn center, completed)
  have hquadratic : 0 < quadratic := by
    change
      0 < ∑ i : Fin n,
        normal i * (shape.mulVec normal) i
    rw [← rationalQuadraticFormProgram_finite]
    exact rationalQuadraticFormProgram_pos
      shape normal hshape hnormal
  have hprecision :
      Nat.size quadratic.den + 1 ≤ inner.length := by
    rw [rationalSqrtContainmentPrecisionProgram_length]
    omega
  rw [rationalEllipsoidGuardedStepProgram_run,
    rationalQuadraticFormProgram_finite]
  exact
    rationalEllipsoidCentralStepProgram_center_error
      center shape normal inner outer index
      hquadratic hprecision

end SymPlGH.Bridge
