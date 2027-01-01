module

public import SymPlGH.Hardness.Ordinary.ChartData
public import SymPlGH.Hardness.Ordinary.GaussSum

/-!
# Walsh characters on the cube of active labels

Section 34 (notation: Walsh expansion on
`F₂^e`), Lemma 35.4 (the grading) and Lemma 35.6. The characters
`χ_v(y) = (-1)^{v·y}` of `F₂^e`, their orthogonality, Walsh inversion, and
the grading of a matrix on the cube: for all `x, x'` the function
`y ↦ B(x, y) conj(B(x', y))` has its Walsh expansion supported on the `v`
with `|v| = |x + x'|`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Hardness.Ordinary
open scoped BigOperators

variable {e : ℕ}

/-- The Walsh character `χ_v(y) = (-1)^{v · y}`. -/
def walsh (v y : Cube e) : ℂ := bitSign (∑ c, v c * y c)

/-- The unit vector of a coordinate. -/
def unitVec (c : Fin e) : Cube e := Pi.single c 1

/-- The unnormalized Walsh coefficient `f̂(v) = Σ_y f(y) χ_v(y)`. -/
def wcoef (f : Cube e → ℂ) (v : Cube e) : ℂ := ∑ y, f y * walsh v y

/-- A function homogeneous of Walsh degree `d`. -/
def IsHom (d : ℕ) (f : Cube e → ℂ) : Prop := ∀ v, hamming v ≠ d → wcoef f v = 0

/-- **The grading** of a matrix on the cube (Section 34): every
`y ↦ B(x, y) conj(B(x', y))` is homogeneous of degree `|x + x'|`. -/
def IsGraded (B : Matrix (Cube e) (Cube e) ℂ) : Prop :=
  ∀ x x', IsHom (hamming (x + x')) fun y => B x y * star (B x' y)

/-- A bit sign squares to one. -/
theorem bitSign_mul_self (d : ZMod 2) : bitSign d * bitSign d = 1 := by
  rw [← bitSign_add]
  have : d + d = 0 := by fin_cases d <;> rfl
  rw [this, bitSign_zero]

/-- A bit sign is real. -/
theorem star_bitSign (d : ZMod 2) : star (bitSign d) = bitSign d := by
  fin_cases d
  · change star (bitSign 0) = bitSign 0
    rw [bitSign_zero, star_one]
  · change star (bitSign 1) = bitSign 1
    rw [bitSign_one, star_neg, star_one]

/-- A bit sign is `1` or `-1`. -/
theorem bitSign_eq (d : ZMod 2) : bitSign d = 1 ∨ bitSign d = -1 := by
  fin_cases d
  · left; exact bitSign_zero
  · right; exact bitSign_one

/-- Walsh characters are multiplicative in the character. -/
theorem walsh_add_left (v w y : Cube e) : walsh (v + w) y = walsh v y * walsh w y := by
  simp only [walsh, Pi.add_apply, add_mul, Finset.sum_add_distrib, bitSign_add]

/-- Walsh characters are multiplicative in the point. -/
theorem walsh_add_right (v y z : Cube e) : walsh v (y + z) = walsh v y * walsh v z := by
  simp only [walsh, Pi.add_apply, mul_add, Finset.sum_add_distrib, bitSign_add]

/-- Walsh characters are symmetric in the character and the point. -/
theorem walsh_comm (v y : Cube e) : walsh v y = walsh y v := by
  simp only [walsh, mul_comm]

/-- The trivial Walsh character is one. -/
@[simp] theorem walsh_zero_left (y : Cube e) : walsh 0 y = 1 := by
  simp [walsh, bitSign_zero]

/-- Every Walsh character is one at the origin. -/
@[simp] theorem walsh_zero_right (v : Cube e) : walsh v 0 = 1 := by
  simp [walsh, bitSign_zero]

/-- A Walsh value squares to one. -/
theorem walsh_mul_self (v y : Cube e) : walsh v y * walsh v y = 1 := bitSign_mul_self _

/-- Walsh values are real. -/
theorem star_walsh (v y : Cube e) : star (walsh v y) = walsh v y := star_bitSign _

/-- The Walsh character of a unit vector `e_c` at `y` is the sign of `y_c`. -/
theorem walsh_unitVec (c : Fin e) (y : Cube e) : walsh (unitVec c) y = bitSign (y c) := by
  unfold walsh unitVec
  congr 1
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The character `χ_v` at `e_c` is the sign of `v_c`. -/
theorem walsh_unitVec_right (c : Fin e) (v : Cube e) : walsh v (unitVec c) = bitSign (v c) := by
  rw [walsh_comm, walsh_unitVec]

/-- The linear form `y ↦ v · y`. -/
def dotForm (v : Cube e) : (Fin e → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun y := ∑ c, v c * y c
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- The dot form of `v` vanishes exactly when `v = 0`. -/
theorem dotForm_eq_zero_iff (v : Cube e) : dotForm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext c
    have := LinearMap.congr_fun h (unitVec c)
    simpa [dotForm, unitVec, Pi.single_apply] using this
  · rintro rfl
    ext y
    simp [dotForm]

/-- **Orthogonality of the characters.** -/
theorem sum_walsh (v : Cube e) : ∑ y, walsh v y = if v = 0 then (2 : ℂ) ^ e else 0 := by
  have h := sum_bitSign (dotForm v)
  simp only [dotForm_eq_zero_iff] at h
  exact h

/-- The sum of all Walsh characters at `y` is `2 ^ e` at the origin and zero elsewhere. -/
theorem sum_walsh_left (y : Cube e) : ∑ v, walsh v y = if y = 0 then (2 : ℂ) ^ e else 0 := by
  simp_rw [walsh_comm _ y]
  exact sum_walsh y

/-- Every point of the cube is its own negative. -/
theorem cube_add_self (y : Cube e) : y + y = 0 := by
  funext c
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this _

/-- Two points of the cube sum to zero exactly when they are equal. -/
theorem cube_add_eq_zero_iff (y z : Cube e) : y + z = 0 ↔ y = z := by
  constructor
  · intro h
    have : y + z + z = z := by rw [h, zero_add]
    rwa [add_assoc, cube_add_self, add_zero] at this
  · rintro rfl; exact cube_add_self y

/-- The number `2 ^ e` is nonzero in `ℂ`. -/
theorem two_pow_ne_zero : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero

/-- **Walsh inversion**: `f(y) = 2^{-e} Σ_v f̂(v) χ_v(y)`. -/
theorem walsh_inversion (f : Cube e → ℂ) (y : Cube e) :
    f y = ((2 : ℂ) ^ e)⁻¹ * ∑ v, wcoef f v * walsh v y := by
  have key : ∑ v, wcoef f v * walsh v y = (2 : ℂ) ^ e * f y := by
    simp only [wcoef, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ y', ∑ v, f y' * walsh v y' * walsh v y = f y' * ∑ v, walsh v (y' + y) := by
      intro y'
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [walsh_add_right]; ring
    simp_rw [this, sum_walsh_left, cube_add_eq_zero_iff]
    simp [mul_comm]
  rw [key, ← mul_assoc, inv_mul_cancel₀ two_pow_ne_zero, one_mul]

/-- Multiplying a function by the character `χ_w` shifts its Walsh coefficients by `w`. -/
theorem wcoef_mul_walsh (f : Cube e → ℂ) (w v : Cube e) :
    wcoef (fun y => f y * walsh w y) v = wcoef f (v + w) := by
  unfold wcoef
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [walsh_add_left]; ring

/-- Walsh coefficients are homogeneous. -/
theorem wcoef_smul (a : ℂ) (f : Cube e → ℂ) (v : Cube e) :
    wcoef (fun y => a * f y) v = a * wcoef f v := by
  simp [wcoef, Finset.mul_sum, mul_assoc]

/-- Walsh coefficients are additive over finite sums. -/
theorem wcoef_sum {ι : Type} (s : Finset ι) (f : ι → Cube e → ℂ) (v : Cube e) :
    wcoef (fun y => ∑ i ∈ s, f i y) v = ∑ i ∈ s, wcoef (f i) v := by
  simp only [wcoef, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The Walsh coefficients of `χ_w` are `2 ^ e` at `w` and zero elsewhere. -/
theorem wcoef_walsh (w v : Cube e) :
    wcoef (walsh w) v = if v + w = 0 then (2 : ℂ) ^ e else 0 := by
  unfold wcoef
  simp_rw [mul_comm (walsh w _), ← walsh_add_left]
  exact sum_walsh _

/-- The Walsh coefficients of `χ_w` are `2 ^ e` at `w` and zero elsewhere. -/
theorem wcoef_walsh' (w v : Cube e) : wcoef (walsh w) v = if v = w then (2 : ℂ) ^ e else 0 := by
  rw [wcoef_walsh]; simp only [cube_add_eq_zero_iff]

/-- A function with a single Walsh coefficient is that character. -/
theorem eq_of_wcoef_single (f : Cube e → ℂ) (w : Cube e) (hf : ∀ v, v ≠ w → wcoef f v = 0)
    (y : Cube e) : f y = ((2 : ℂ) ^ e)⁻¹ * wcoef f w * walsh w y := by
  rw [walsh_inversion f y, Finset.sum_eq_single w]
  · ring
  · intro v _ hv; rw [hf v hv, zero_mul]
  · simp

/-- **The exact zero** (Lemma 35.6): a weight that does not depend on the
coordinates in `D` pairs to zero with a function whose Walsh coefficients
vanish on the `v` disjoint from `D`. -/
theorem sum_mul_eq_zero (D : Finset (Fin e)) (w g : Cube e → ℂ)
    (hw : ∀ c ∈ D, ∀ y, w (y + unitVec c) = w y)
    (hg : ∀ v, (∀ c ∈ D, v c = 0) → wcoef g v = 0) : ∑ y, w y * g y = 0 := by
  have hexp : ∀ y, g y = ((2 : ℂ) ^ e)⁻¹ * ∑ v, wcoef g v * walsh v y := walsh_inversion g
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : ∀ c ∈ D, v c = 0
  · simp [hg v hv]
  · push Not at hv
    obtain ⟨c, hc, hvc⟩ := hv
    have h1 : v c = 1 := by
      have key : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      exact key _ hvc
    set S := ∑ y, w y * (((2 : ℂ) ^ e)⁻¹ * (wcoef g v * walsh v y))
    have hS : S = -S := by
      calc S = ∑ y, w (y + unitVec c) * (((2 : ℂ) ^ e)⁻¹ * (wcoef g v * walsh v (y + unitVec c))) :=
            (Equiv.sum_comp (Equiv.addRight (unitVec c)) _).symm
        _ = ∑ y, -(w y * (((2 : ℂ) ^ e)⁻¹ * (wcoef g v * walsh v y))) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hw c hc, walsh_add_right, walsh_unitVec_right, h1, bitSign_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    have : (2 : ℂ) * S = 0 := by linear_combination hS
    simpa using this

end SymPlGH.Hardness.Ordinary.Chart
