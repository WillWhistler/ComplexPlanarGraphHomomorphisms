module

public import SymPlGH.Paper.OrderEight.Main

/-!
# Gadget values differ by fourth roots of unity

The roots of unity of `ℚ(i)` are the fourth roots of unity. A root of unity `z = a + b i` is an
algebraic integer, and so is its conjugate; hence `2a = z + z̄` and `(2b)² = -(z - z̄)²` are
rational algebraic integers, that is integers, while `a² + b² = z z̄ = 1`. So `(2a, 2b)` is one of
`(±2, 0), (0, ±2)` and `z ∈ {±1, ±i}`. Consequently any two nonzero entries of a plane gadget of
`C` or of `C ⊗ ε` with one or two terminals differ by a fourth root of unity.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open QuadraticAlgebra

theorem algebraMap_eq_mk (q : ℚ) : algebraMap ℚ GaussianRat q = ⟨q, 0⟩ := by
  ext <;> simp

theorem isIntegral_rat_of_algebraMap {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ GaussianRat q)) :
    ∃ n : ℤ, (n : ℚ) = q := by
  have hq : IsIntegral ℤ q :=
    isIntegral_algebraMap_iff.mp h
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨n, by simpa using hn⟩

/-- **The roots of unity of `ℚ(i)` are the fourth roots of unity.** -/
theorem pow_four_of_isOfFinOrder {z : GaussianRat} (h : IsOfFinOrder z) : z ^ 4 = 1 := by
  obtain ⟨n, hn, hz⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hzi : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)
  have hsi : IsIntegral ℤ (star z) :=
    IsIntegral.of_pow hn (by rw [← star_pow, hz, star_one]; exact isIntegral_one)
  -- the trace
  have htr : z + star z = algebraMap ℚ GaussianRat (2 * z.re) := by
    rw [algebraMap_eq_mk]; ext <;> simp [re_star, im_star]
    ring
  obtain ⟨A, hA⟩ := isIntegral_rat_of_algebraMap (htr ▸ hzi.add hsi)
  -- the imaginary part
  have hdi : (z - star z) ^ 2 = algebraMap ℚ GaussianRat (-(2 * z.im) ^ 2) := by
    rw [algebraMap_eq_mk]; ext <;> simp [re_star, im_star, sq]
    ring
  obtain ⟨C, hC⟩ := isIntegral_rat_of_algebraMap (hdi ▸ (hzi.sub hsi).pow 2)
  have hBi : IsIntegral ℤ (2 * z.im) := by
    have h2 : IsIntegral ℤ ((2 * z.im) ^ 2) := by
      have : (2 * z.im) ^ 2 = ((-C : ℤ) : ℚ) := by push_cast; rw [hC]; ring
      rw [this]; exact isIntegral_algebraMap
    exact IsIntegral.of_pow two_pos h2
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp hBi
  have hB' : (B : ℚ) = 2 * z.im := by simpa using hB
  -- the norm
  have hnm : z * star z = algebraMap ℚ GaussianRat (z.re ^ 2 + z.im ^ 2) := by
    rw [algebraMap_eq_mk]; ext <;> simp [re_star, im_star, sq]
    ring
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : (algebraMap ℚ GaussianRat (z.re ^ 2 + z.im ^ 2)) ^ n = 1 := by
      rw [← hnm, mul_pow, hz, ← star_pow, hz, star_one, one_mul]
    rw [← map_pow, ← map_one (algebraMap ℚ GaussianRat)] at h1
    exact (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').mp
      (FaithfulSMul.algebraMap_injective ℚ GaussianRat h1)
  have hAB : A ^ 2 + B ^ 2 = 4 := by
    have : ((A : ℚ)) ^ 2 + ((B : ℚ)) ^ 2 = 4 := by rw [hA, hB']; linear_combination 4 * hnorm
    exact_mod_cast this
  have hz' : z = ⟨(A : ℚ) / 2, (B : ℚ) / 2⟩ := by
    ext
    · simp only; rw [hA]; ring
    · simp only; rw [hB']; ring
  have hAr : -2 ≤ A ∧ A ≤ 2 := by constructor <;> nlinarith [sq_nonneg B]
  have hBr : -2 ≤ B ∧ B ≤ 2 := by constructor <;> nlinarith [sq_nonneg A]
  obtain ⟨hA1, hA2⟩ := hAr
  obtain ⟨hB1, hB2⟩ := hBr
  rw [hz']
  interval_cases A <;> interval_cases B <;> norm_num at hAB
  · rw [show (⟨((-2 : ℤ) : ℚ) / 2, ((0 : ℤ) : ℚ) / 2⟩ : GaussianRat) = -1 by ext <;> norm_num]
    norm_num
  · rw [show (⟨((0 : ℤ) : ℚ) / 2, ((-2 : ℤ) : ℚ) / 2⟩ : GaussianRat) = -gaussI by
      ext <;> norm_num]
    rw [neg_pow, gaussI_pow_four]; norm_num
  · rw [show (⟨((0 : ℤ) : ℚ) / 2, ((2 : ℤ) : ℚ) / 2⟩ : GaussianRat) = gaussI by ext <;> norm_num]
    exact gaussI_pow_four
  · rw [show (⟨((2 : ℤ) : ℚ) / 2, ((0 : ℤ) : ℚ) / 2⟩ : GaussianRat) = 1 by ext <;> norm_num]
    norm_num

/-- **Two-terminal gadgets of `C`**: any two nonzero entries differ by a fourth root of unity. -/
theorem orderEight_gadget_fourth_two {f : (Fin 2 → Fin 8) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues orderEight 2) (x y : Fin 2 → Fin 8) (hx : f x ≠ 0)
    (hy : f y ≠ 0) : (f x / f y) ^ 4 = 1 :=
  pow_four_of_isOfFinOrder (orderEight_gadget_torsion_two hf x y hx hy)

/-- **One-terminal gadgets of `C`**: any two nonzero entries differ by a fourth root of unity. -/
theorem orderEight_gadget_fourth_one {f : (Fin 1 → Fin 8) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues orderEight 1) (x y : Fin 1 → Fin 8) (hx : f x ≠ 0)
    (hy : f y ≠ 0) : (f x / f y) ^ 4 = 1 :=
  pow_four_of_isOfFinOrder (orderEight_gadget_torsion_one hf x y hx hy)

/-- Two-terminal gadgets of `C ⊗ ε`: nonzero entries differ by fourth roots of unity. -/
theorem orderEightTwin_gadget_fourth_two {f : (Fin 2 → Fin 16) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues orderEightTwin 2) (x y : Fin 2 → Fin 16)
    (hx : f x ≠ 0) (hy : f y ≠ 0) : (f x / f y) ^ 4 = 1 :=
  pow_four_of_isOfFinOrder (orderEightTwin_gadget_torsion_two hf x y hx hy)

/-- One-terminal gadgets of `C ⊗ ε`: nonzero entries differ by fourth roots of unity. -/
theorem orderEightTwin_gadget_fourth_one {f : (Fin 1 → Fin 16) → GaussianRat}
    (hf : f ∈ SymPlGH.Paper.gadgetValues orderEightTwin 1) (x y : Fin 1 → Fin 16)
    (hx : f x ≠ 0) (hy : f y ≠ 0) : (f x / f y) ^ 4 = 1 :=
  pow_four_of_isOfFinOrder (orderEightTwin_gadget_torsion_one hf x y hx hy)

end SymPlGH.Paper.OrderEight
