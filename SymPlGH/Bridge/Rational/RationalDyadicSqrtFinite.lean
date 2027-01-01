module

public import SymPlGH.Bridge.Rational.RationalDyadicSqrtArgumentFinite
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtProgram

/-!
# Exact readout and real error bound for the dyadic square-root machine
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

/-- The source-paid program prints precisely the semantic lower bracket. -/
theorem rationalDyadicSqrtProgram_eq_lower
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicSqrtProgram.run
        (value, precision) =
      rationalDyadicSqrtLower
        value precision.length := by
  rw [rationalDyadicSqrtProgram_run,
    rationalDyadicSqrtArgumentProgram_sqrt]
  rfl

/-- The printed rational is a lower bracket for the real square root,
with strict error smaller than one physical dyadic grid step. -/
theorem rationalDyadicSqrtProgram_real_bounds
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 ≤ value) :
    (rationalDyadicSqrtProgram.run
      (value, precision) : ℝ) ≤
        Real.sqrt (value : ℝ) ∧
      Real.sqrt (value : ℝ) <
        (rationalDyadicSqrtProgram.run
          (value, precision) : ℝ) +
          1 / (2 : ℝ) ^ precision.length := by
  rw [rationalDyadicSqrtProgram_eq_lower]
  exact rationalDyadicSqrtLower_real_bounds
    value precision.length hvalue

/-- If the scaled radicand reaches one, the printed denominator bracket
is strictly positive and can be used in a rational update. -/
theorem rationalDyadicSqrtProgram_pos_of_scaled_one
    (value : ℚ) (precision : List ℕ)
    (hscaled :
      1 ≤ value * ((2 : ℚ) ^ precision.length) ^ 2) :
    0 < rationalDyadicSqrtProgram.run
      (value, precision) := by
  rw [rationalDyadicSqrtProgram_eq_lower]
  unfold rationalDyadicSqrtLower
    rationalDyadicSqrtNumerator
  apply div_pos
  · exact_mod_cast
      (Nat.sqrt_pos.mpr
        (Nat.floor_pos.mpr hscaled))
  · positivity

/-- Binary precision at least the denominator's canonical bit length
makes the printed square-root bracket positive for every positive
rational radicand. -/
theorem rationalDyadicSqrtProgram_pos_of_den_size
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision : Nat.size value.den ≤ precision.length) :
    0 < rationalDyadicSqrtProgram.run
      (value, precision) := by
  let power : ℚ := (2 : ℚ) ^ precision.length
  have hden : (0 : ℚ) < value.den := by
    exact_mod_cast value.den_pos
  have hnum : (1 : ℚ) ≤ value.num := by
    have hpositive : 0 < value.num :=
      Rat.num_pos.mpr hvalue
    exact_mod_cast (show (1 : ℤ) ≤ value.num by omega)
  have hdenPower : (value.den : ℚ) ≤ power := by
    have hdenNat : value.den < 2 ^ precision.length :=
      Nat.size_le.mp hprecision
    dsimp [power]
    exact_mod_cast (Nat.le_of_lt hdenNat)
  have hmul : value * (value.den : ℚ) =
      (value.num : ℚ) := by
    nth_rewrite 1 [← value.num_div_den]
    field_simp
  have hfirst : 1 ≤ value * power := by
    calc
      1 ≤ (value.num : ℚ) := hnum
      _ = value * (value.den : ℚ) := hmul.symm
      _ ≤ value * power :=
        mul_le_mul_of_nonneg_left hdenPower hvalue.le
  have hpower : 1 ≤ power := by
    dsimp [power]
    exact one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
  apply rationalDyadicSqrtProgram_pos_of_scaled_one
  change 1 ≤ value * power ^ 2
  nlinarith [mul_nonneg
    (sub_nonneg.mpr hfirst)
    (sub_nonneg.mpr hpower)]

/-- The reciprocal of the printed lower bracket is a rational upper
bracket for the inverse real square root. Its error is controlled by
the same grid step divided by the product of the two positive roots. -/
theorem rationalDyadicSqrtReciprocalProgram_real_bounds
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision : Nat.size value.den ≤ precision.length) :
    let lower : ℝ :=
      (rationalDyadicSqrtProgram.run
        (value, precision) : ℝ)
    let root : ℝ := Real.sqrt (value : ℝ)
    let step : ℝ := 1 / (2 : ℝ) ^ precision.length
    1 / root ≤
        (rationalDyadicSqrtReciprocalProgram.run
          (value, precision) : ℝ) ∧
      (rationalDyadicSqrtReciprocalProgram.run
          (value, precision) : ℝ) - 1 / root <
        step / (lower * root) := by
  let lower : ℝ :=
    (rationalDyadicSqrtProgram.run
      (value, precision) : ℝ)
  let root : ℝ := Real.sqrt (value : ℝ)
  let step : ℝ := 1 / (2 : ℝ) ^ precision.length
  have hlower : 0 < lower := by
    dsimp [lower]
    exact_mod_cast
      (rationalDyadicSqrtProgram_pos_of_den_size
        value precision hvalue hprecision)
  have hroot : 0 < root := by
    apply Real.sqrt_pos.2
    exact_mod_cast hvalue
  have hbounds := rationalDyadicSqrtProgram_real_bounds
    value precision hvalue.le
  have hle : lower ≤ root := hbounds.1
  have hlt : root - lower < step := by
    dsimp [step, root, lower]
    linarith [hbounds.2]
  have hprod : 0 < lower * root := mul_pos hlower hroot
  have hcast :
      (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ) = 1 / lower := by
    simp [lower]
  rw [hcast]
  constructor
  · exact one_div_le_one_div_of_le hlower hle
  · have hidentity :
        1 / lower - 1 / root =
          (root - lower) / (lower * root) := by
      field_simp
    rw [hidentity]
    exact (div_lt_div_iff₀ hprod hprod).2
      (mul_lt_mul_of_pos_right hlt hprod)

/-- If one dyadic step is at most half the real square root, the
reciprocal error is strictly below `2·step/q`. This removes the printed
lower bracket from the error denominator. -/
theorem rationalDyadicSqrtReciprocalProgram_guard_error
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision : Nat.size value.den ≤ precision.length)
    (hguard :
      2 * (1 / (2 : ℝ) ^ precision.length) ≤
        Real.sqrt (value : ℝ)) :
    (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ) -
      1 / Real.sqrt (value : ℝ) <
        2 * (1 / (2 : ℝ) ^ precision.length) /
          (value : ℝ) := by
  let lower : ℝ :=
    (rationalDyadicSqrtProgram.run
      (value, precision) : ℝ)
  let root : ℝ := Real.sqrt (value : ℝ)
  let step : ℝ := 1 / (2 : ℝ) ^ precision.length
  have hroot : 0 < root := by
    apply Real.sqrt_pos.2
    exact_mod_cast hvalue
  have hvalueReal : (0 : ℝ) < value := by
    exact_mod_cast hvalue
  have hstep : 0 < step := by
    dsimp [step]
    positivity
  have hbounds := rationalDyadicSqrtProgram_real_bounds
    value precision hvalue.le
  have hhalf : root < 2 * lower := by
    dsimp [root, lower, step] at hguard ⊢
    linarith [hbounds.2]
  have hrootSquare : root ^ 2 = (value : ℝ) := by
    dsimp [root]
    exact Real.sq_sqrt hvalueReal.le
  have hproduct :
      (value : ℝ) < 2 * (lower * root) := by
    nlinarith [mul_pos hroot (sub_pos.mpr hhalf)]
  have hlower : 0 < lower := by
    dsimp [lower]
    exact_mod_cast
      (rationalDyadicSqrtProgram_pos_of_den_size
        value precision hvalue hprecision)
  have hdenom : 0 < lower * root :=
    mul_pos hlower hroot
  have hupper :=
    (rationalDyadicSqrtReciprocalProgram_real_bounds
      value precision hvalue hprecision).2
  change
    (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ) -
      1 / root < 2 * step / (value : ℝ)
  calc
    _ < step / (lower * root) := hupper
    _ < 2 * step / (value : ℝ) := by
      apply (div_lt_div_iff₀ hdenom hvalueReal).2
      nlinarith [mul_lt_mul_of_pos_left hproduct hstep]

/-- One extra precision bit beyond the positive rational's denominator
size guarantees that two grid steps fit below its real square root. -/
theorem rationalDyadicSqrt_guard_of_den_size
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision :
      Nat.size value.den + 1 ≤ precision.length) :
    2 * (1 / (2 : ℝ) ^ precision.length) ≤
      Real.sqrt (value : ℝ) := by
  let power : ℝ := (2 : ℝ) ^ precision.length
  have hpower : 0 < power := by
    dsimp [power]
    positivity
  have hdenNat :
      2 * value.den ≤ 2 ^ precision.length := by
    calc
      2 * value.den ≤
          2 * 2 ^ Nat.size value.den :=
        Nat.mul_le_mul_left 2
          (Nat.le_of_lt (Nat.lt_size_self value.den))
      _ = 2 ^ (Nat.size value.den + 1) := by
        rw [pow_succ]
        omega
      _ ≤ 2 ^ precision.length :=
        Nat.pow_le_pow_right (by decide) hprecision
  have hdenPower :
      2 * (value.den : ℝ) ≤ power := by
    dsimp [power]
    exact_mod_cast hdenNat
  have hden : (1 : ℝ) ≤ value.den := by
    exact_mod_cast value.den_pos
  have hnum : (1 : ℝ) ≤ value.num := by
    have hpositive : 0 < value.num :=
      Rat.num_pos.mpr hvalue
    exact_mod_cast (show (1 : ℤ) ≤ value.num by omega)
  have hmul :
      (value : ℝ) * (value.den : ℝ) =
        (value.num : ℝ) := by
    have hq : value * (value.den : ℚ) =
        (value.num : ℚ) := by
      nth_rewrite 1 [← value.num_div_den]
      field_simp
    exact_mod_cast hq
  have hsquare :
      (2 * (value.den : ℝ)) ^ 2 ≤ power ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdenPower 2
  have hdenSquare :
      (value.den : ℝ) ≤ (value.den : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((value.den : ℝ) - 1)]
  have hpowerSquare :
      4 * (value.den : ℝ) ≤ power ^ 2 := by
    nlinarith
  have hvalueReal : (0 : ℝ) < value := by
    exact_mod_cast hvalue
  have hscaled :
      4 ≤ (value : ℝ) * power ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left
      hpowerSquare hvalueReal.le]
  have hsq :
      (2 / power) ^ 2 ≤ (value : ℝ) := by
    rw [div_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hpower)).2
    nlinarith
  have hroot := (Real.le_sqrt
    (by positivity : (0 : ℝ) ≤ 2 / power)
    hvalueReal.le).2 hsq
  simpa [power, div_eq_mul_inv] using hroot

/-- A physical precision list one bit longer than the denominator size
gives an explicit reciprocal error bound with no extra guard premise. -/
theorem rationalDyadicSqrtReciprocalProgram_den_size_error
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision :
      Nat.size value.den + 1 ≤ precision.length) :
    (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ) -
      1 / Real.sqrt (value : ℝ) <
        2 * (1 / (2 : ℝ) ^ precision.length) /
          (value : ℝ) :=
  rationalDyadicSqrtReciprocalProgram_guard_error
    value precision hvalue
    (by omega)
    (rationalDyadicSqrt_guard_of_den_size
      value precision hvalue hprecision)

/-- Multiplying the reciprocal approximation by a real displacement
scales its absolute error by the displacement's absolute value. -/
theorem rationalDyadicSqrtReciprocalProgram_scaled_error
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision :
      Nat.size value.den + 1 ≤ precision.length)
    (displacement : ℝ) :
    |displacement *
        (rationalDyadicSqrtReciprocalProgram.run
          (value, precision) : ℝ) -
      displacement / Real.sqrt (value : ℝ)| ≤
        |displacement| *
          (2 * (1 / (2 : ℝ) ^ precision.length) /
            (value : ℝ)) := by
  have hnonneg :
      0 ≤
        (rationalDyadicSqrtReciprocalProgram.run
          (value, precision) : ℝ) -
          1 / Real.sqrt (value : ℝ) :=
    sub_nonneg.mpr
      (rationalDyadicSqrtReciprocalProgram_real_bounds
        value precision hvalue (by omega)).1
  have herror :=
    rationalDyadicSqrtReciprocalProgram_den_size_error
      value precision hvalue hprecision
  have hidentity :
      displacement *
          (rationalDyadicSqrtReciprocalProgram.run
            (value, precision) : ℝ) -
        displacement / Real.sqrt (value : ℝ) =
          displacement *
            ((rationalDyadicSqrtReciprocalProgram.run
              (value, precision) : ℝ) -
                1 / Real.sqrt (value : ℝ)) := by
    ring
  rw [hidentity, abs_mul, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_left
    herror.le (abs_nonneg _)

end SymPlGH.Bridge
