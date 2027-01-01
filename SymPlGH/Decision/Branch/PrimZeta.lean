module

public import SymPlGH.Decision.Branch.PrimaryData
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The root of unity `exp(2πi/2^t)` by square roots

The certificate of Lemma 45.1 writes the two-power values as powers of
`ζ = exp(2πi/2^t)` (`zetaTwo`). A finite real sentence pins `ζ` without trigonometry:
`ζ₀ = 1`, `ζ₁ = −1`, `ζ₂ = i` is the square root of `−1` with positive imaginary part,
and for `k ≥ 2` the square root of `ζ_k` with positive real part is `ζ_{k+1}`
(`zetaTwo_sq`, `zetaTwo_two`, `re_zetaTwo_pos`, `eq_zetaTwo_succ`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open Complex

/-- The root `zetaTwo t` is `exp(2πi/2^t)`. -/
theorem zetaTwo_eq (t : ℕ) : zetaTwo t = exp (((2 * Real.pi / (2 ^ t : ℕ) : ℝ) : ℂ) * I) := by
  unfold zetaTwo
  congr 1
  push_cast
  ring

/-- The root `zetaTwo 0` is `1`. -/
theorem zetaTwo_zero : zetaTwo 0 = 1 := by
  rw [zetaTwo]; simp

/-- The root `zetaTwo 1` is `-1`. -/
theorem zetaTwo_one : zetaTwo 1 = -1 := by
  rw [zetaTwo]
  have : (2 * Real.pi * I / ((2 ^ 1 : ℕ) : ℂ)) = Real.pi * I := by push_cast; ring
  rw [this, exp_pi_mul_I]

/-- The square of `zetaTwo (t + 1)` is `zetaTwo t`. -/
theorem zetaTwo_sq (t : ℕ) : zetaTwo (t + 1) ^ 2 = zetaTwo t := by
  rw [zetaTwo, zetaTwo, ← exp_natCast_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- The root `zetaTwo 2` is `i`. -/
theorem zetaTwo_two : zetaTwo 2 = I := by
  have h := zetaTwo_sq 1
  rw [zetaTwo_one] at h
  have hre : 0 < (zetaTwo 2).im := by
    rw [zetaTwo_eq, exp_ofReal_mul_I_im]
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have : (2 : ℝ) * Real.pi / ((2 ^ 2 : ℕ) : ℝ) = Real.pi / 2 := by push_cast; ring
      rw [this]; linarith [Real.pi_pos]
  have : (zetaTwo 2 - I) * (zetaTwo 2 + I) = 0 := by
    have : zetaTwo 2 ^ 2 + 1 = 0 := by rw [h]; ring
    linear_combination this - I_sq
  rcases mul_eq_zero.1 this with e | e
  · exact sub_eq_zero.1 e
  · exfalso
    have := congrArg Complex.im e
    simp at this
    linarith

/-- For `t ≥ 3` the real part of `zetaTwo t` is positive. -/
theorem re_zetaTwo_pos {t : ℕ} (ht : 3 ≤ t) : 0 < (zetaTwo t).re := by
  rw [zetaTwo_eq, exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : (0 : ℝ) < 2 * Real.pi / ((2 ^ t : ℕ) : ℝ) := by positivity
    linarith [Real.pi_pos]
  · have h8 : (8 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
      have : (2 : ℕ) ^ 3 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
      exact_mod_cast this
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]

/-- **The square root of `ζ_k` with positive real part is `ζ_{k+1}`** (`k ≥ 2`). -/
theorem eq_zetaTwo_succ {t : ℕ} (ht : 2 ≤ t) {z : ℂ} (hz : z ^ 2 = zetaTwo t) (hre : 0 < z.re) :
    z = zetaTwo (t + 1) := by
  have h := zetaTwo_sq t
  have : (z - zetaTwo (t + 1)) * (z + zetaTwo (t + 1)) = 0 := by
    linear_combination hz - h
  rcases mul_eq_zero.1 this with e | e
  · exact sub_eq_zero.1 e
  · exfalso
    have e' := congrArg Complex.re e
    simp only [add_re, zero_re] at e'
    have := re_zetaTwo_pos (t := t + 1) (by omega)
    linarith

/-- The square root of `−1` with positive imaginary part is `ζ₂`. -/
theorem eq_zetaTwo_two {z : ℂ} (hz : z ^ 2 = -1) (him : 0 < z.im) : z = zetaTwo 2 := by
  rw [zetaTwo_two]
  have : (z - I) * (z + I) = 0 := by linear_combination hz - I_sq
  rcases mul_eq_zero.1 this with e | e
  · exact sub_eq_zero.1 e
  · exfalso
    have := congrArg Complex.im e
    simp at this
    linarith

end SymPlGH.Decision.Branch
