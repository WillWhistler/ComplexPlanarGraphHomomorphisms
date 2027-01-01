module

public import SymPlGH.Complexity.Structured.RationalDyadicSqrtArgumentProgram
public import SymPlGH.Core.Rational.RationalDyadicSqrtApprox
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic

/-!
# Physical readout of the dyadic square-root argument

The source-paid integer printer computes the natural floor of the
scaled rational radicand. Applying the integer square root to that
output yields the checked lower dyadic bracket.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Core

/-- The physical integer argument is the natural floor of the
scaled rational radicand, even for a negative source rational. -/
theorem rationalDyadicSqrtArgumentProgram_eq_natFloor
    (value : ℚ) (precision : List ℕ) :
    rationalDyadicSqrtArgumentProgram.run
        (value, precision) =
      ⌊value * ((2 : ℚ) ^ precision.length) ^ 2⌋₊ := by
  rw [rationalDyadicSqrtArgumentProgram_run]
  let power : ℕ := 2 ^ precision.length
  have hscaled :
      value * ((power : ℚ) ^ 2) =
        ((value.num * ((power ^ 2 : ℕ) : ℤ) : ℤ) : ℚ) /
          (value.den : ℚ) := by
    calc
      value * (power : ℚ) ^ 2 =
          ((value.num : ℚ) / (value.den : ℚ)) *
            (power : ℚ) ^ 2 := by
        rw [value.num_div_den]
      _ = _ := by
        push_cast
        ring
  have hfloor :
      ⌊value * ((power : ℚ) ^ 2)⌋ =
        (value.num * ((power ^ 2 : ℕ) : ℤ)) /
          (value.den : ℤ) := by
    rw [hscaled]
    exact Rat.floor_intCast_div_natCast _ _
  have hpowerQ :
      (2 : ℚ) ^ precision.length =
        (power : ℚ) := by
    simp [power]
  rw [hpowerQ]
  change
    ((value.num * ((power ^ 2 : ℕ) : ℤ)) /
      (value.den : ℤ)).toNat =
        ⌊value * ((power : ℚ) ^ 2)⌋₊
  rw [← Int.floor_toNat, hfloor]

/-- The semantic square root of the printed integer is exactly the
numerator in the dyadic bracket theorem. -/
theorem rationalDyadicSqrtArgumentProgram_sqrt
    (value : ℚ) (precision : List ℕ) :
    Nat.sqrt
      (rationalDyadicSqrtArgumentProgram.run
        (value, precision)) =
      rationalDyadicSqrtNumerator
        value precision.length := by
  rw [rationalDyadicSqrtArgumentProgram_eq_natFloor]
  rfl

/-- The dyadic quotient has a strict one-grid-step real error bound. -/
theorem rationalDyadicSqrtArgumentProgram_real_bounds
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 ≤ value) :
    ((Nat.sqrt
        (rationalDyadicSqrtArgumentProgram.run
          (value, precision)) : ℚ) /
        (2 : ℚ) ^ precision.length : ℝ) ≤
        Real.sqrt (value : ℝ) ∧
      Real.sqrt (value : ℝ) <
        ((Nat.sqrt
          (rationalDyadicSqrtArgumentProgram.run
            (value, precision)) : ℚ) /
          (2 : ℚ) ^ precision.length : ℝ) +
          1 / (2 : ℝ) ^ precision.length := by
  rw [rationalDyadicSqrtArgumentProgram_sqrt]
  simpa only [rationalDyadicSqrtLower,
    Rat.cast_div, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_ofNat] using
    (rationalDyadicSqrtLower_real_bounds
      value precision.length hvalue)

end SymPlGH.Bridge
