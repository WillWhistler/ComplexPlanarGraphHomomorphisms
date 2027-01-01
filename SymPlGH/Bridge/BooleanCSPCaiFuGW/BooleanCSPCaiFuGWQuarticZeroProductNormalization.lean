module

public import Mathlib.Tactic

/-!
# Exact normalization in the zero-product quartic case

The S₂ and M₁S₁ binary tables have nonzero middle entries away
from the exceptional fourth power. Two fixed Bézout identities
certify the choice of the resulting hard parameter pair.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykQuartic

variable {K : Type} [Field K]

/-- The hardness conditions on the parameters `a, b`, starting with `ab ≠ 0` and `ab ≠ 1`. -/
structure HardParameters (a b : K) : Prop where
  nonzeroProduct : a * b ≠ 0
  nonRankOne : a * b ≠ 1
  differentPowers : a ^ 4 ≠ b ^ 4
  negativeException : ¬ (a * b = -1 ∧ a ^ 4 + b ^ 4 = 0)

/-- The hard parameter condition is symmetric in the two parameters. -/
theorem HardParameters.swap {a b : K} (h : HardParameters a b) : HardParameters b a := by
  refine ⟨?_, ?_, h.differentPowers.symm, ?_⟩
  · simpa only [mul_comm b a] using h.nonzeroProduct
  · simpa only [mul_comm b a] using h.nonRankOne
  · simpa only [mul_comm b a, add_comm (b ^ 4) (a ^ 4)] using h.negativeException

/-- The coordinate `(a + a⁵) / a⁴`. -/
def s2First (a : K) : K := (a + a ^ 5) / a ^ 4
/-- The coordinate `a³ / a⁴`. -/
def s2Last (a : K) : K := a ^ 3 / a ^ 4
/-- The coordinate `(2a + a⁵) / (1 + a⁴)`. -/
def m1s1First (a : K) : K := (2 * a + a ^ 5) / (1 + a ^ 4)
/-- The coordinate `a³ / (1 + a⁴)`. -/
def m1s1Last (a : K) : K := a ^ 3 / (1 + a ^ 4)

private theorem s2_parameters (a : K) (ha : a ≠ 0) :
    let y := a ^ 4
    s2First a * s2Last a = (y + 1) / y ∧
      s2First a ^ 4 - s2Last a ^ 4 = ((y + 1) ^ 4 - y ^ 2) / y ^ 3 ∧
      s2First a ^ 4 + s2Last a ^ 4 = ((y + 1) ^ 4 + y ^ 2) / y ^ 3 := by
  dsimp only [s2First, s2Last]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha] <;> ring

private theorem m1s1_parameters (a : K) (ha : 1 + a ^ 4 ≠ 0) :
    let y := a ^ 4
    m1s1First a * m1s1Last a = y * (y + 2) / (y + 1) ^ 2 ∧
      m1s1First a ^ 4 - m1s1Last a ^ 4 = y * ((y + 2) ^ 4 - y ^ 2) / (y + 1) ^ 4 ∧
      m1s1First a ^ 4 + m1s1Last a ^ 4 = y * ((y + 2) ^ 4 + y ^ 2) / (y + 1) ^ 4 := by
  have plus : a ^ 4 + 1 ≠ 0 := by simpa only [add_comm (a ^ 4)] using ha
  dsimp only [m1s1First, m1s1Last]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, plus] <;> ring

variable [CharZero K]

private theorem s2_negativeException (a : K) (ha : a ≠ 0) :
    ¬ (s2First a * s2Last a = -1 ∧ s2First a ^ 4 + s2Last a ^ 4 = 0) := by
  let y := a ^ 4
  have yNonzero : y ≠ 0 := pow_ne_zero _ ha
  obtain ⟨product, _, sum⟩ := s2_parameters a ha
  intro ⟨hProduct, hSum⟩
  change s2First a * s2Last a = (y + 1) / y at product
  change s2First a ^ 4 + s2Last a ^ 4 = ((y + 1) ^ 4 + y ^ 2) / y ^ 3 at sum
  rw [product] at hProduct
  rw [sum] at hSum
  have two : y + 1 = (-1 : K) * y := (div_eq_iff yNonzero).mp hProduct
  have half : y = -(1 : K) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
    linear_combination two
  have numerator := (div_eq_zero_iff.mp hSum).resolve_right (pow_ne_zero _ yNonzero)
  rw [half] at numerator
  norm_num at numerator

private theorem m1s1_negativeException (a : K) (ha : a ≠ 0) (scale : 1 + a ^ 4 ≠ 0) :
    ¬ (m1s1First a * m1s1Last a = -1 ∧ m1s1First a ^ 4 + m1s1Last a ^ 4 = 0) := by
  let y := a ^ 4
  have yNonzero : y ≠ 0 := pow_ne_zero _ ha
  have plus : y + 1 ≠ 0 := by simpa only [y, add_comm (a ^ 4)] using scale
  obtain ⟨product, _, sum⟩ := m1s1_parameters a scale
  intro ⟨hProduct, hSum⟩
  change m1s1First a * m1s1Last a = y * (y + 2) / (y + 1) ^ 2 at product
  change m1s1First a ^ 4 + m1s1Last a ^ 4 = y * ((y + 2) ^ 4 + y ^ 2) / (y + 1) ^ 4 at sum
  rw [product] at hProduct
  rw [sum] at hSum
  have productZero : 2 * y ^ 2 + 4 * y + 1 = 0 := by
    have eq := (div_eq_iff (pow_ne_zero 2 plus)).mp hProduct
    linear_combination eq
  have sumZero : (y + 2) ^ 4 + y ^ 2 = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp hSum).resolve_right (pow_ne_zero _ plus))).resolve_left yNonzero
  have impossible : (401 : K) = 0 := by
    linear_combination (32 * y ^ 3 + 178 * y ^ 2 + 316 * y - 47) * productZero +
      (28 - 64 * y) * sumZero
  norm_num at impossible

private theorem fourthPowerTests_disjoint (y : K)
    (first : (y + 1) ^ 4 - y ^ 2 = 0) : (y + 2) ^ 4 - y ^ 2 ≠ 0 := by
  intro second
  have impossible : (1365 : K) = 0 := by
    linear_combination (-204 * y ^ 3 - 1466 * y ^ 2 - 3508 * y - 3611) * first +
      (204 * y ^ 3 + 650 * y ^ 2 + 500 * y + 311) * second
  norm_num at impossible

/-- Away from the exceptional fourth power, one of the two literal
zero-product replacements has hard normalized parameters. -/
theorem zeroRight_some_normalized (a : K) (ha : a ≠ 0) (scale : 1 + a ^ 4 ≠ 0) :
    HardParameters (s2First a) (s2Last a) ∨ HardParameters (m1s1First a) (m1s1Last a) := by
  let y := a ^ 4
  have yNonzero : y ≠ 0 := pow_ne_zero _ ha
  have plus : y + 1 ≠ 0 := by simpa only [y, add_comm (a ^ 4)] using scale
  by_cases first : (y + 1) ^ 4 - y ^ 2 = 0
  · right
    have plusTwo : y + 2 ≠ 0 := by
      intro zero
      have value : y = -2 := by linear_combination zero
      rw [value] at first
      norm_num at first
    obtain ⟨product, difference, _⟩ := m1s1_parameters a scale
    change m1s1First a * m1s1Last a = y * (y + 2) / (y + 1) ^ 2 at product
    change m1s1First a ^ 4 - m1s1Last a ^ 4 = y * ((y + 2) ^ 4 - y ^ 2) / (y + 1) ^ 4 at difference
    refine ⟨?_, ?_, ?_, m1s1_negativeException a ha scale⟩
    · rw [product]
      exact div_ne_zero (mul_ne_zero yNonzero plusTwo) (pow_ne_zero _ plus)
    · rw [product]
      intro one
      have eq := (div_eq_iff (pow_ne_zero 2 plus)).mp one
      have impossible : (1 : K) = 0 := by linear_combination -eq
      exact one_ne_zero impossible
    · apply sub_ne_zero.mp
      rw [difference]
      exact div_ne_zero (mul_ne_zero yNonzero (fourthPowerTests_disjoint y first)) (pow_ne_zero _ plus)
  · left
    obtain ⟨product, difference, _⟩ := s2_parameters a ha
    change s2First a * s2Last a = (y + 1) / y at product
    change s2First a ^ 4 - s2Last a ^ 4 = ((y + 1) ^ 4 - y ^ 2) / y ^ 3 at difference
    refine ⟨?_, ?_, ?_, s2_negativeException a ha⟩
    · rw [product]
      exact div_ne_zero plus yNonzero
    · rw [product]
      intro one
      have eq := (div_eq_iff yNonzero).mp one
      have impossible : (1 : K) = 0 := by linear_combination eq
      exact one_ne_zero impossible
    · apply sub_ne_zero.mp
      rw [difference]
      exact div_ne_zero first (pow_ne_zero _ yNonzero)

/-- If `a ^ 4 = -1` then `(2 a) ^ 4 = -16` and `1 + (2 a) ^ 4 ≠ 0`. -/
theorem zeroRight_rescaled_fourth_power (a : K) (ha : a ^ 4 = -1) :
    (2 * a) ^ 4 = -16 ∧ 1 + (2 * a) ^ 4 ≠ 0 := by
  have power : (2 * a) ^ 4 = (-16 : K) := by rw [mul_pow, ha]; norm_num
  exact ⟨power, by rw [power]; norm_num⟩

end SymPlGH.Bridge.KowalczykQuartic
