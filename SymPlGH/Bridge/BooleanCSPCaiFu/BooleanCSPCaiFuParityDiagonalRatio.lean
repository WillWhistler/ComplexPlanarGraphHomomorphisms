module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLeftParityDiagonal
public import Mathlib.Analysis.Complex.Norm

/-!
# A right diagonal with no positive power of its ratio equal to one

A nonunit complex norm already prevents a finite multiplicative
order. On the unit circle the right-shore parity convolution has
ratio `2*x^3/(1+x^2)`, of strictly larger norm when `x^4 ≠ 1`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

private theorem norm_one_add_sq_lt_two {z : ℂ} (unit : ‖z‖ = 1)
    (different : z ^ 2 ≠ 1) : ‖1 + z ^ 2‖ < 2 := by
  let w := z ^ 2
  have normW : ‖w‖ = 1 := by simp [w, norm_pow, unit]
  have squares : w.re ^ 2 + w.im ^ 2 = 1 := by
    calc
      _ = ‖w‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      _ = 1 := by rw [normW, one_pow]
  have realSmall : w.re < 1 := by
    by_contra! large
    have realOne : w.re = 1 := by nlinarith [sq_nonneg w.im, sq_nonneg (w.re - 1)]
    have imaginaryZero : w.im = 0 := by rw [realOne] at squares; nlinarith
    exact different (Complex.ext (by simpa using realOne) (by simpa using imaginaryZero))
  have squareNorm : ‖1 + w‖ ^ 2 = 2 + 2 * w.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    nlinarith [squares]
  change ‖1 + w‖ < 2
  by_contra! large
  nlinarith [sq_nonneg (‖1 + w‖ - 2)]

private theorem diagonal_denom_ne_zero {K : Type} [Field K] {x : K}
    (fourth : x ^ 4 ≠ 1) : 1 + x ^ 2 ≠ 0 := by
  intro zero
  have square : x ^ 2 = -1 := by linear_combination zero
  apply fourth
  calc
    x ^ 4 = (x ^ 2) ^ 2 := by ring
    _ = 1 := by rw [square]; norm_num

private theorem no_positive_power_of_norm {K : Type} [Field K]
    (embed : K →+* ℂ) {x : K} (normDifferent : ‖embed x‖ ≠ 1)
    (n : ℕ) (positive : 0 < n) : x ^ n ≠ 1 := by
  intro power
  apply normDifferent
  have image : (embed x) ^ n = 1 := by simpa using congrArg embed power
  exact Complex.norm_eq_one_of_pow_eq_one image positive.ne'

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The actual right diagonal can be chosen with a ratio whose
positive powers are all different from one, keeping a nonzero scale. -/
theorem exists_caiFuActualDiagonal_noPositivePower
    (embed : K →+* ℂ)
    (parity : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (parityValue : parity.sourceValue = (caiFuEvenParitySignature (F := K) 3).table)
    (scale x : K) (scaleNonzero : scale ≠ 0) (xNonzero : x ≠ 0) (fourth : x ^ 4 ≠ 1)
    (capValue : ∀ u v : Fin 2,
      cap.sourceValue ![u,v] = if u = v then (if u = 0 then scale else scale * x) else 0) :
    ∃ (diagonal : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) (scalar ratio : K),
      scalar ≠ 0 ∧ ratio ≠ 0 ∧ (∀ n : ℕ, 0 < n → ratio ^ n ≠ 1) ∧
        (∀ u v : Fin 2, diagonal.sourceValue ![u,v] =
          if u = v then (if u = 0 then scalar else scalar * ratio) else 0) := by
  by_cases unit : ‖embed x‖ = 1
  · have denom := diagonal_denom_ne_zero fourth
    let scalar := scale ^ 4 * (1 + x ^ 2)
    let ratio := 2 * x ^ 3 / (1 + x ^ 2)
    have twoNonzero : (2 : K) ≠ 0 := by
      intro zero
      exact (by norm_num : (2 : ℂ) ≠ 0)
        (by simpa only [map_ofNat, map_zero] using congrArg embed zero)
    have sourceDifferent : x ^ 2 ≠ 1 := by
      intro equal
      apply fourth
      calc
        x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = 1 := by rw [equal, one_pow]
    have imageDifferent : (embed x) ^ 2 ≠ 1 := by
      intro same
      apply sourceDifferent
      apply embed.injective
      simpa only [map_pow, map_one] using same
    have normDenom := norm_one_add_sq_lt_two unit imageDifferent
    have normDenomPositive : 0 < ‖1 + (embed x)^2‖ := by
      apply norm_pos_iff.mpr
      intro imageZero
      apply denom
      apply embed.injective
      simpa only [map_add, map_one, map_pow, map_zero] using imageZero
    have normRatio : ‖embed ratio‖ > 1 := by
      have normTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [ratio, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat,
        norm_div, norm_mul, norm_pow, normTwo, unit, one_pow, mul_one]
      exact (lt_div_iff₀ normDenomPositive).mpr (by simpa using normDenom)
    refine ⟨caiFuRightDiagonalFromLeftParity parity cap, scalar, ratio,
      mul_ne_zero (pow_ne_zero _ scaleNonzero) denom,
      div_ne_zero (mul_ne_zero twoNonzero (pow_ne_zero _ xNonzero)) denom,
      no_positive_power_of_norm embed normRatio.ne', ?_⟩
    intro u v
    rw [caiFuRightDiagonalFromLeftParity_value parity cap parityValue scale x capValue]
    have last : scalar * ratio = scale ^ 4 * (2 * x ^ 3) := by
      dsimp [scalar, ratio]
      field_simp
    split_ifs <;> simp [scalar, last]
  · exact ⟨cap, scale, x, scaleNonzero, xNonzero, no_positive_power_of_norm embed unit, capValue⟩

end SymPlGH.Bridge
