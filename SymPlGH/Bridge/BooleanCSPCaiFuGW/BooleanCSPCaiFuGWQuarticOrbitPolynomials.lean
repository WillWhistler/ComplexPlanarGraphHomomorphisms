module

public import Mathlib.Tactic

/-!
# Kowalczyk's quartic orbit polynomials

The quantities in Lemma 44 test the nonsingularity, spectrum and
cyclic starter of the three Chapter 4 transfer gadgets. The common
powers of `X - 1` have been removed from the tests.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

section Coefficients

variable {R : Type*} [CommRing R]

/-- The polynomial `-x - y - 1`. -/
def b1 (x y : R) : R := -x - y - 1
/-- The polynomial `x³ + x² + y`. -/
def c1 (x y : R) : R := x ^ 3 + x ^ 2 + y
/-- The polynomial `-x²`. -/
def d1 (x : R) : R := -x ^ 2

/-- The linear coefficient of the quartic test of the fourth transfer. -/
def b4 (x y : R) : R :=
  2 * x ^ 4 - 2 * x ^ 3 - 2 * x ^ 2 - 2 * x * y - 2 * x - y ^ 2 - 2 * y

/-- The quadratic coefficient of the quartic test of the fourth transfer. -/
def c4 (x y : R) : R :=
  x ^ 7 - x ^ 6 - 4 * x ^ 5 - x ^ 4 * y + 8 * x ^ 4 + 5 * x ^ 3 * y + 3 * x ^ 3 +
    x ^ 2 * y ^ 2 + 5 * x ^ 2 * y + x ^ 2 + 4 * x * y ^ 2 + 3 * x * y + y ^ 3 + y ^ 2

/-- The constant coefficient of the quartic test of the fourth transfer. -/
def d4 (x y : R) : R :=
  -x * (2 * x + y) *
    (x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 + x ^ 2 * y + 2 * x ^ 2 + 2 * x * y + x + y ^ 2 + y)

/-- The cyclic factor of the quartic test of the fourth transfer. -/
def cyclic4 (x y : R) : R :=
  (x + y + 1) * (x ^ 5 - x ^ 4 + x ^ 3 + x ^ 2 * y + 3 * x ^ 2 + 3 * x * y + y ^ 2)

/-- The linear coefficient of the quartic test of the fifth transfer. -/
def b5 (x y : R) : R :=
  2 * x ^ 4 - x ^ 3 - 3 * x ^ 2 - x * y - x - y ^ 2 - 3 * y - 1

/-- The quadratic coefficient of the quartic test of the fifth transfer. -/
def c5 (x y : R) : R :=
  x ^ 7 - x ^ 6 - 2 * x ^ 5 - 2 * x ^ 4 * y - 2 * x ^ 4 + 2 * x ^ 3 * y + 5 * x ^ 3 +
    x ^ 2 * y ^ 2 + 6 * x ^ 2 * y + 7 * x ^ 2 + x * y ^ 2 + 2 * x * y + y ^ 3 + 4 * y ^ 2 + 4 * y

/-- The constant coefficient of the quartic test of the fifth transfer. -/
def d5 (x y : R) : R :=
  -(x ^ 2 + y + 1) * (x ^ 6 - 2 * x ^ 4 + 2 * x ^ 2 * y + 5 * x ^ 2 + y ^ 2 + 2 * y)

/-- The polynomial `c₁³ - b₁³ d₁`. -/
def obstruction1 (x y : R) : R := c1 x y ^ 3 - b1 x y ^ 3 * d1 x

/-- The quartic test of the fourth transfer. -/
def test4 (x y : R) : R :=
  d4 x y * (c4 x y ^ 3 - b4 x y ^ 3 * d4 x y) * cyclic4 x y

/-- The quartic test of the fifth transfer. -/
def test5 (x y : R) : R :=
  d5 x y * (c5 x y ^ 3 - b5 x y ^ 3 * d5 x y) * (y + 2)

/-- The M₄ test at product minus one has just the three printed
exceptional values of the quartic sum. -/
theorem test4_neg_one (y : R) :
    test4 (-1) y = 2 * y ^ 3 * (y - 2) ^ 8 * (y + 2) ^ 4 := by
  unfold test4 b4 c4 d4 cyclic4
  ring

end Coefficients

section Parametrization

variable {K : Type*} [Field K]

/-- Away from the three exceptional products, the vanishing M₁
spectrum test admits a one-variable polynomial parametrization. -/
theorem parametrization_of_obstruction1 {x y : K}
    (xZero : x ≠ 0) (xOne : x ≠ 1) (xNegOne : x ≠ -1)
    (obstructed : obstruction1 x y = 0) :
    ∃ t : K, x = t ^ 3 ∧ y = (t ^ 3 + 1) * t ^ 2 * (1 + t ^ 2) := by
  have xPlus : x + 1 ≠ 0 := fun h => xNegOne (eq_neg_of_add_eq_zero_left h)
  have cubic : (x ^ 3 + x ^ 2 + y) ^ 3 = x ^ 2 * (x + y + 1) ^ 3 := by
    unfold obstruction1 b1 c1 d1 at obstructed
    linear_combination obstructed
  have sumNonzero : x + y + 1 ≠ 0 := by
    intro zero
    rw [zero, zero_pow (by decide : 3 ≠ 0), mul_zero] at cubic
    have empty : x ^ 3 + x ^ 2 + y = 0 := by
      by_contra nonzero
      exact (pow_ne_zero 3 nonzero) cubic
    have contradiction : (x - 1) * (x + 1) ^ 2 = 0 := by
      linear_combination empty - zero
    exact (mul_ne_zero (sub_ne_zero.mpr xOne)
      (pow_ne_zero 2 xPlus)) contradiction
  let r := (x ^ 3 + x ^ 2 + y) / (x + y + 1)
  have ratioCube : r ^ 3 = x ^ 2 := by
    dsimp only [r]
    rw [div_pow, div_eq_iff (pow_ne_zero 3 sumNonzero)]
    exact cubic
  have ratioNonzero : r ≠ 0 := by
    intro zero
    exact (pow_ne_zero 2 xZero) (by simpa [zero] using ratioCube.symm)
  have ratioNotOne : r ≠ 1 := by
    intro one
    have square : x ^ 2 = 1 := by simpa [one] using ratioCube.symm
    have contradiction : (x - 1) * (x + 1) = 0 := by
      linear_combination square
    exact (mul_ne_zero (sub_ne_zero.mpr xOne) xPlus) contradiction
  have cross : x ^ 3 + x ^ 2 + y = r * (x + y + 1) := by
    exact (div_eq_iff sumNonzero).mp (rfl : (x ^ 3 + x ^ 2 + y) / (x + y + 1) = r)
  have linear : (1 - r) * (y - (x + 1) * r * (1 + r)) = 0 := by
    linear_combination cross + (x + 1) * ratioCube
  have yInRatio : y = (x + 1) * r * (1 + r) :=
    sub_eq_zero.mp ((mul_eq_zero.mp linear).resolve_left (sub_ne_zero.mpr ratioNotOne.symm))
  let t := x / r
  have cube : t ^ 3 = x := by
    dsimp only [t]
    rw [div_pow, ratioCube, div_eq_iff (pow_ne_zero 2 xZero)]
    ring
  have square : t ^ 2 = r := by
    dsimp only [t]
    rw [div_pow, ← ratioCube, div_eq_iff (pow_ne_zero 2 ratioNonzero)]
    ring
  exact ⟨t, cube.symm, by simpa only [cube, square] using yInRatio⟩

end Parametrization

end SymPlGH.Bridge.KowalczykQuartic
