module

public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.Order.Int.LeastGreatest

/-!
# Exact error of source-paid dyadic rational flooring

The program's precision is the number of physically supplied frames.
Its result is the greatest dyadic grid point at or below the input,
with error strictly below one grid step. The bound also holds after
casting the printed rational values to real numbers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- The physical signed quotient computes the mathematical floor of
the power-of-two-scaled rational input. -/
theorem rationalDyadicFloorProgram_eq_floor
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicFloorProgram.run
        (value, precision) =
      (⌊value * (2 : ℚ) ^ precision.length⌋ : ℚ) /
        (2 : ℚ) ^ precision.length := by
  rw [rationalDyadicFloorProgram_run]
  let power : ℕ := 2 ^ precision.length
  have hscaled :
      value * (power : ℚ) =
        ((value.num * (power : ℤ) : ℤ) : ℚ) /
          (value.den : ℚ) := by
    calc
      value * (power : ℚ) =
          ((value.num : ℚ) / (value.den : ℚ)) *
            (power : ℚ) := by
        rw [value.num_div_den]
      _ = _ := by
        push_cast
        ring
  have hfloor :
      ⌊value * (power : ℚ)⌋ =
        (value.num * (power : ℤ)) /
          (value.den : ℤ) := by
    rw [hscaled]
    exact Rat.floor_intCast_div_natCast _ _
  have hpowerZ :
      (2 ^ precision.length : ℤ) =
        (power : ℤ) := by
    simp [power]
  have hpowerQ :
      (2 ^ precision.length : ℚ) =
        (power : ℚ) := by
    simp [power]
  rw [hpowerZ, hpowerQ]
  exact congrArg (fun floorValue : ℤ =>
    (floorValue : ℚ) /
      (power : ℚ)) hfloor.symm

/-- The rounded value is at most the rational source value. -/
theorem rationalDyadicFloorProgram_le
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicFloorProgram.run
        (value, precision) ≤ value := by
  rw [rationalDyadicFloorProgram_eq_floor]
  have hpower : 0 < (2 : ℚ) ^ precision.length := by
    positivity
  exact (div_le_iff₀ hpower).2
    (Int.floor_le _)

/-- The source value is strictly below the rounded value plus one
dyadic grid step. -/
theorem rationalDyadicFloorProgram_lt_add_step
    (value : ℚ) (precision : List ℕ) :
    value <
      rationalDyadicFloorProgram.run
          (value, precision) +
        1 / (2 : ℚ) ^ precision.length := by
  rw [rationalDyadicFloorProgram_eq_floor]
  have hpower : 0 < (2 : ℚ) ^ precision.length := by
    positivity
  calc
    value <
        ((⌊value * (2 : ℚ) ^ precision.length⌋ : ℚ) + 1) /
          (2 : ℚ) ^ precision.length :=
      (lt_div_iff₀ hpower).2
        (Int.lt_floor_add_one _)
    _ =
        (⌊value * (2 : ℚ) ^ precision.length⌋ : ℚ) /
            (2 : ℚ) ^ precision.length +
          1 / (2 : ℚ) ^ precision.length := by
      ring

/-- The rational rounding error lies in one half-open grid cell. -/
theorem rationalDyadicFloorProgram_error
    (value : ℚ) (precision : List ℕ) :
    0 ≤ value -
      rationalDyadicFloorProgram.run
        (value, precision) ∧
    value -
      rationalDyadicFloorProgram.run
        (value, precision) <
        1 / (2 : ℚ) ^ precision.length := by
  constructor
  · exact sub_nonneg.mpr
      (rationalDyadicFloorProgram_le value precision)
  · apply sub_lt_iff_lt_add.mpr
    simpa only [add_comm] using
      (rationalDyadicFloorProgram_lt_add_step
        value precision)

/-- The same exact error bound holds for the real values used by an
ellipsoid state. -/
theorem rationalDyadicFloorProgram_error_real
    (value : ℚ) (precision : List ℕ) :
    0 ≤ (value : ℝ) -
      (rationalDyadicFloorProgram.run
        (value, precision) : ℝ) ∧
    (value : ℝ) -
      (rationalDyadicFloorProgram.run
        (value, precision) : ℝ) <
        1 / (2 : ℝ) ^ precision.length := by
  obtain ⟨hlower, hupper⟩ :=
    rationalDyadicFloorProgram_error value precision
  constructor
  · exact_mod_cast hlower
  · have hcast :
        ((value -
          rationalDyadicFloorProgram.run
            (value, precision) : ℚ) : ℝ) <
          ((1 / (2 : ℚ) ^ precision.length : ℚ) : ℝ) := by
        exact_mod_cast hupper
    simpa only [Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using hcast

end SymPlGH.Bridge
