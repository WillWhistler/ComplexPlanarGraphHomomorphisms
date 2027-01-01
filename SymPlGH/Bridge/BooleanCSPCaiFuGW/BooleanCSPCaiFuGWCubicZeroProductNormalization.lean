module

public import Mathlib.Tactic

/-!
# Exact cubic zero-product normalization

The S₂ and M₄S₁ replacements give normalized generators with
nonzero product. The anti-product test uses the full twelfth-power
exception of the planar cubic classification.
-/

@[expose] public section

namespace SymPlGH.Bridge.KowalczykCubic

variable {K : Type} [Field K]

/-- The hardness conditions on the parameters `a, b`, starting with `ab ≠ 0` and `ab ≠ 1`. -/
structure HardParameters (a b : K) : Prop where
  nonzeroProduct : a * b ≠ 0
  nonRankOne : a * b ≠ 1
  differentPowers : a ^ 3 ≠ b ^ 3
  outsideAnti : ¬ (a * b = -1 ∧ a ^ 12 = 1)

/-- The hard parameter condition is symmetric in the two parameters. -/
theorem HardParameters.swap {a b : K} (h : HardParameters a b) : HardParameters b a := by
  refine ⟨?_, ?_, h.differentPowers.symm, ?_⟩
  · simpa only [mul_comm b a] using h.nonzeroProduct
  · simpa only [mul_comm b a] using h.nonRankOne
  · intro ⟨product, power⟩
    have productA : a * b = -1 := (mul_comm a b).trans product
    have powers : a ^ 12 * b ^ 12 = 1 := by rw [← mul_pow, productA]; norm_num
    exact h.outsideAnti ⟨productA, by simpa only [power, mul_one] using powers⟩

/-- The coordinate `(a + a⁴) / a³`. -/
def s2First (a : K) : K := (a + a ^ 4) / a ^ 3
/-- The coordinate `a² / a³`. -/
def s2Last (a : K) : K := a ^ 2 / a ^ 3
/-- The coordinate `(2a + a⁴) / (1 + a³)`. -/
def m4s1First (a : K) : K := (2 * a + a ^ 4) / (1 + a ^ 3)
/-- The coordinate `a² / (1 + a³)`. -/
def m4s1Last (a : K) : K := a ^ 2 / (1 + a ^ 3)

private theorem s2_parameters (a : K) (ha : a ≠ 0) :
    let y := a ^ 3
    s2First a * s2Last a = (y + 1) / y ∧
      s2First a ^ 3 - s2Last a ^ 3 = ((y + 1) ^ 3 - y) / y ^ 2 ∧
      s2First a ^ 3 = (y + 1) ^ 3 / y ^ 2 := by
  dsimp only [s2First, s2Last]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha] <;> ring

private theorem m4s1_parameters (a : K) (ha : 1 + a ^ 3 ≠ 0) :
    let y := a ^ 3
    m4s1First a * m4s1Last a = y * (y + 2) / (y + 1) ^ 2 ∧
      m4s1First a ^ 3 - m4s1Last a ^ 3 = y * ((y + 2) ^ 3 - y) / (y + 1) ^ 3 ∧
      m4s1Last a ^ 3 = y ^ 2 / (y + 1) ^ 3 := by
  have plus : a ^ 3 + 1 ≠ 0 := by simpa only [add_comm (a ^ 3)] using ha
  dsimp only [m4s1First, m4s1Last]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [ha, plus] <;> ring

variable [CharZero K]

private theorem s2_outsideAnti (a : K) (ha : a ≠ 0) :
    ¬ (s2First a * s2Last a = -1 ∧ s2First a ^ 12 = 1) := by
  let y := a ^ 3
  have yNonzero : y ≠ 0 := pow_ne_zero _ ha
  obtain ⟨product, _, cube⟩ := s2_parameters a ha
  intro ⟨hProduct, power⟩
  change s2First a * s2Last a = (y + 1) / y at product
  change s2First a ^ 3 = (y + 1) ^ 3 / y ^ 2 at cube
  rw [product] at hProduct
  have eq := (div_eq_iff yNonzero).mp hProduct
  have half : y = -(1 : K) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : K) ≠ 0)).mpr
    linear_combination eq
  have exactCube : s2First a ^ 3 = (1 : K) / 2 := by rw [cube, half]; norm_num
  have powerForm : s2First a ^ 12 = (s2First a ^ 3) ^ 4 := by rw [← pow_mul]
  rw [powerForm, exactCube] at power
  norm_num at power

private theorem m4s1_outsideAnti (a : K) (scale : 1 + a ^ 3 ≠ 0) :
    ¬ (m4s1First a * m4s1Last a = -1 ∧ m4s1First a ^ 12 = 1) := by
  let y := a ^ 3
  let q := y + 1
  have plus : q ≠ 0 := by simpa only [q, y, add_comm (a ^ 3)] using scale
  obtain ⟨product, _, cube⟩ := m4s1_parameters a scale
  intro ⟨hProduct, power⟩
  have powerLast : m4s1Last a ^ 12 = 1 := by
    have both : m4s1First a ^ 12 * m4s1Last a ^ 12 = 1 := by rw [← mul_pow, hProduct]; norm_num
    simpa only [power, one_mul] using both
  change m4s1First a * m4s1Last a = y * (y + 2) / q ^ 2 at product
  change m4s1Last a ^ 3 = y ^ 2 / q ^ 3 at cube
  rw [product] at hProduct
  have quad : 2 * q ^ 2 = 1 := by
    have eq := (div_eq_iff (pow_ne_zero 2 plus)).mp hProduct
    dsimp only [q] at eq ⊢
    linear_combination eq
  have exactCube : m4s1Last a ^ 3 = 6 * q - 4 := by
    rw [cube]
    apply (div_eq_iff (pow_ne_zero 3 plus)).mpr
    calc
      y ^ 2 = (q - 1) ^ 2 := by dsimp only [q]; ring
      _ = _ := by linear_combination (-3 * q ^ 2 + 2 * q - 1) * quad
  have powerForm : m4s1Last a ^ 12 = (m4s1Last a ^ 3) ^ 4 := by rw [← pow_mul]
  rw [powerForm, exactCube] at powerLast
  have squared : (6 * q - 4) ^ 2 = 34 - 48 * q := by linear_combination 18 * quad
  have eq : 3264 * q = 2307 := by
    have twoSquares : (6 * q - 4) ^ 4 = (34 - 48 * q) ^ 2 := by
      calc
        (6 * q - 4) ^ 4 = ((6 * q - 4) ^ 2) ^ 2 := pow_mul _ 2 2
        _ = _ := congrArg (fun x : K => x ^ 2) squared
    rw [twoSquares] at powerLast
    linear_combination 1152 * quad - powerLast
  have squares := congrArg (fun x : K => x ^ 2) eq
  have impossible : (9198 : K) = 0 := by
    linear_combination 2 * squares - 3264 ^ 2 * quad
  norm_num at impossible

private theorem cubicPowerTests_disjoint (y : K)
    (first : (y + 1) ^ 3 - y = 0) : (y + 2) ^ 3 - y ≠ 0 := by
  intro second
  have impossible : (61 : K) = 0 := by
    linear_combination (3 * y ^ 2 + 27 * y + 53) * first + (-3 * y ^ 2 - 18 * y + 1) * second
  norm_num at impossible

/-- When the right parameter is zero, one of the `S₂` and `M₄S₁` normalisations gives hard
    parameters. -/
theorem zeroRight_some_normalized (a : K) (ha : a ≠ 0) (scale : 1 + a ^ 3 ≠ 0) :
    HardParameters (s2First a) (s2Last a) ∨ HardParameters (m4s1First a) (m4s1Last a) := by
  let y := a ^ 3
  have yNonzero : y ≠ 0 := pow_ne_zero _ ha
  have plus : y + 1 ≠ 0 := by simpa only [y, add_comm (a ^ 3)] using scale
  by_cases first : (y + 1) ^ 3 - y = 0
  · right
    have plusTwo : y + 2 ≠ 0 := by
      intro zero
      have value : y = -2 := by linear_combination zero
      rw [value] at first
      norm_num at first
    obtain ⟨product, difference, _⟩ := m4s1_parameters a scale
    change m4s1First a * m4s1Last a = y * (y + 2) / (y + 1) ^ 2 at product
    change m4s1First a ^ 3 - m4s1Last a ^ 3 = y * ((y + 2) ^ 3 - y) / (y + 1) ^ 3 at difference
    refine ⟨?_, ?_, ?_, m4s1_outsideAnti a scale⟩
    · rw [product]
      exact div_ne_zero (mul_ne_zero yNonzero plusTwo) (pow_ne_zero _ plus)
    · rw [product]
      intro one
      have eq := (div_eq_iff (pow_ne_zero 2 plus)).mp one
      have impossible : (1 : K) = 0 := by linear_combination -eq
      exact one_ne_zero impossible
    · apply sub_ne_zero.mp
      rw [difference]
      exact div_ne_zero (mul_ne_zero yNonzero (cubicPowerTests_disjoint y first)) (pow_ne_zero _ plus)
  · left
    obtain ⟨product, difference, _⟩ := s2_parameters a ha
    change s2First a * s2Last a = (y + 1) / y at product
    change s2First a ^ 3 - s2Last a ^ 3 = ((y + 1) ^ 3 - y) / y ^ 2 at difference
    refine ⟨?_, ?_, ?_, s2_outsideAnti a ha⟩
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

/-- If `a ^ 3 = -1` then `1 + (2 a) ^ 3 ≠ 0`. -/
theorem zeroRight_rescaled_cube (a : K) (ha : a ^ 3 = -1) : 1 + (2 * a) ^ 3 ≠ 0 := by
  rw [mul_pow, ha]
  norm_num

end SymPlGH.Bridge.KowalczykCubic
