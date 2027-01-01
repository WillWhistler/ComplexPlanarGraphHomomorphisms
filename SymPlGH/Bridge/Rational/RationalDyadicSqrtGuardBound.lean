module

public import SymPlGH.Bridge.Rational.RationalDyadicSqrtFinite

/-!
# Bounded reciprocal square-root bracket

The source-paid denominator-size guard gives a lower square-root
bracket greater than half the true root. Its printed reciprocal is
therefore at most twice the true reciprocal.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- The computed reciprocal, multiplied by the true square root,
lies between zero and two. -/
theorem rationalDyadicSqrtReciprocalProgram_mul_sqrt_le_two
    (value : ℚ) (precision : List ℕ)
    (hvalue : 0 < value)
    (hprecision :
      Nat.size value.den + 1 ≤ precision.length) :
    let reciprocal : ℝ :=
      (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ)
    let root : ℝ := Real.sqrt (value : ℝ)
    0 ≤ reciprocal * root ∧
      reciprocal * root ≤ 2 := by
  let lower : ℝ :=
    (rationalDyadicSqrtProgram.run
      (value, precision) : ℝ)
  let root : ℝ := Real.sqrt (value : ℝ)
  have hlower : 0 < lower := by
    dsimp [lower]
    exact_mod_cast
      rationalDyadicSqrtProgram_pos_of_den_size
        value precision hvalue (by omega)
  have hroot : 0 < root := by
    apply Real.sqrt_pos.2
    exact_mod_cast hvalue
  have hbounds :=
    rationalDyadicSqrtProgram_real_bounds
      value precision hvalue.le
  have hguard :=
    rationalDyadicSqrt_guard_of_den_size
      value precision hvalue hprecision
  have hhalf : root ≤ 2 * lower := by
    dsimp [root, lower] at hbounds hguard ⊢
    linarith [hbounds.2]
  have hreciprocal :
      (rationalDyadicSqrtReciprocalProgram.run
        (value, precision) : ℝ) =
        1 / lower := by
    simp [lower]
  dsimp only
  rw [hreciprocal]
  constructor
  · positivity
  · have hquotient : root / lower ≤ 2 :=
      (div_le_iff₀ hlower).2 hhalf
    dsimp [root] at hquotient
    simpa only [div_eq_mul_inv, one_mul,
      mul_comm] using hquotient

end SymPlGH.Bridge
