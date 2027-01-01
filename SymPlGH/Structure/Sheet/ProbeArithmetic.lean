module

public import SymPlGH.Structure.Sheet.Cubic
public import SymPlGH.Structure.Sheet.Nontorsion
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Arithmetic of the word probe

Section 40, ordinary mode.

* `cubicFactor_ne_zero`: both factors of the path of length three (Lemma 25.3) have positive real
  part.
* `threeRatio_of_torsion`: at a root-of-unity parameter the ratio
  `c(1)/c(0)` is `(3 + z⁻¹)/(3 + z)` with `z = κ²`.
* `exists_power_not_isOfFinOrder`: if `κ_j` torsion forces `h_j`
  nontorsion, some positive power `P` makes every `κ_j^P h_j` nontorsion.
  For each `j` at most one exponent is bad.
* `twoNorm`: the `2`-adic norm as an endomorphism of `ℚ`, and
  `twoNorm_axis`: for `α ≠ β` the two axis sums `4^α + 4^β` and
  `2 · 2^α 2^β` of the normalized two-step path have `2`-adic norms `K` and
  `K · 2^{-g}` with `g ≥ 1`, because `1 + 4^n` is odd.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Structure

open scoped ComplexConjugate

/-- Both factors `c(0), c(1)` of Lemma 25.3 have real part at least
`1 + |κ|²`; in particular they are nonzero. -/
theorem cubicFactor_ne_zero {κ : ℂ} (hκ : κ ≠ 0) (s u : Bool) : cubicFactor κ s u ≠ 0 := by
  intro h
  have re := congrArg Complex.re h
  rw [Complex.zero_re] at re
  unfold cubicFactor at re
  have nsq : 0 ≤ Complex.normSq κ := Complex.normSq_nonneg κ
  split_ifs at re
  · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, Complex.normSq_apply] at re
    norm_num at re
    nlinarith [sq_nonneg κ.re, sq_nonneg κ.im]
  · have unit : ‖conj κ / κ‖ = 1 := by
      rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hκ)]
    have bound : -1 ≤ (conj κ / κ).re := by
      have := Complex.abs_re_le_norm (conj κ / κ)
      rw [unit] at this
      exact (abs_le.mp this).1
    simp only [Complex.add_re, Complex.ofReal_re] at re
    norm_num at re
    linarith

/-- At a root-of-unity parameter, `c(1)/c(0) = (3 + z⁻¹)/(3 + z)` with
`z = κ²` (Lemma 25.2). -/
theorem threeRatio_of_torsion {κ : ℂ} (torsion : IsOfFinOrder κ) :
    cubicFactor κ false true / cubicFactor κ false false = (3 + (κ ^ 2)⁻¹) / (3 + κ ^ 2) := by
  obtain ⟨n, npos, hn⟩ := isOfFinOrder_iff_pow_eq_one.mp torsion
  have norm : ‖κ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hn npos.ne'
  have nsq : Complex.normSq κ = 1 := by rw [Complex.normSq_eq_norm_sq, norm, one_pow]
  have hκ : κ ≠ 0 := by
    intro h; rw [h, norm_zero] at norm; exact zero_ne_one norm
  have inv : conj κ = κ⁻¹ := by
    rw [Complex.inv_def, nsq, inv_one, Complex.ofReal_one, mul_one]
  unfold cubicFactor
  simp only [Bool.false_eq_true, ↓reduceIte, nsq, Complex.ofReal_one, inv]
  congr 1
  · field_simp
    ring
  · ring

/-- Lemma 25.2: a positive power `P` with every `κ_j^P h_j` nontorsion. -/
theorem exists_power_not_isOfFinOrder {Γ E : Type} [CommGroup Γ] [Finite E] (κ h : E → Γ)
    (good : ∀ j, IsOfFinOrder (κ j) → ¬ IsOfFinOrder (h j)) :
    ∃ P : ℕ, 0 < P ∧ ∀ j, ¬ IsOfFinOrder (κ j ^ P * h j) := by
  let bad (j : E) : Set ℕ := {P | IsOfFinOrder (κ j ^ P * h j)}
  have single (j : E) : (bad j).Subsingleton := by
    intro P hP P' hP'
    by_contra ne
    have key : ∀ a b : ℕ, a < b → a ∈ bad j → b ∈ bad j → False := by
      intro a b hab ha hb
      have diff : κ j ^ (b - a) = (κ j ^ b * h j) * (κ j ^ a * h j)⁻¹ := by
        obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
        rw [Nat.add_sub_cancel_left, pow_add]
        group
      have kt : IsOfFinOrder (κ j) :=
        IsOfFinOrder.of_pow (by rw [diff]; exact (hb.mul ha.inv)) (by omega)
      apply good j kt
      have : h j = (κ j ^ a)⁻¹ * (κ j ^ a * h j) := by group
      rw [this]
      exact (kt.pow.inv).mul ha
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact key P P' lt hP hP'
    · exact key P' P gt hP' hP
  have finite : (({0} : Set ℕ) ∪ ⋃ j, bad j).Finite :=
    (Set.finite_singleton 0).union (Set.finite_iUnion fun j => (single j).finite)
  obtain ⟨P, hP⟩ := finite.exists_notMem
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, not_or, not_exists] at hP
  exact ⟨P, Nat.pos_of_ne_zero hP.1, fun j => hP.2 j⟩

/-- The `2`-adic norm as a monoid-with-zero endomorphism of `ℚ`. -/
def twoNorm : ℚ →*₀ ℚ where
  toFun := padicNorm 2
  map_zero' := padicNorm.zero
  map_one' := padicNorm.one
  map_mul' := padicNorm.mul

/-- The two-norm is the `2`-adic norm. -/
theorem twoNorm_apply (x : ℚ) : twoNorm x = padicNorm 2 x := rfl

/-- The two-norm of a nonzero rational is nonzero. -/
theorem twoNorm_ne_zero {x : ℚ} (hx : x ≠ 0) : twoNorm x ≠ 0 := padicNorm.ne_zero hx

/-- The two-norm of two is one half. -/
theorem twoNorm_two : twoNorm 2 = 2⁻¹ := by
  have := padicNorm.padicNorm_p_of_prime (p := 2)
  rw [twoNorm_apply]
  exact_mod_cast this

/-- The two-norm of `2 ^ k` is `2 ^ (-k)`. -/
theorem twoNorm_two_zpow (k : ℤ) : twoNorm ((2 : ℚ) ^ k) = (2⁻¹ : ℚ) ^ k := by
  rw [map_zpow₀, twoNorm_two]

/-- The two-norm of `1 + 4 ^ n` is one for `n ≠ 0`. -/
theorem twoNorm_one_add_four_pow {n : ℕ} (hn : n ≠ 0) : twoNorm (1 + 4 ^ n) = 1 := by
  have cast : (1 + 4 ^ n : ℚ) = ((1 + 4 ^ n : ℤ) : ℚ) := by push_cast; rfl
  rw [cast, twoNorm_apply, padicNorm.int_eq_one_iff]
  intro two
  have four : (2 : ℤ) ∣ 4 ^ n := dvd_pow (by norm_num) hn
  have : (2 : ℤ) ∣ 1 := (Int.dvd_add_left four).mp two
  omega

/-- One axis of the normalized two-step path in the `2`-adic norm
(Corollary 4.6 and Theorem 25.5, ordinary mode): for exponents `α ≠ β`, the sums over the
middle bit, `4^α + 4^β` at equal end bits and `2^α 2^β + 2^β 2^α` at
different end bits, have norms `K` and `K · 2^{-g}` with `g ≥ 1`. -/
theorem twoNorm_axis {α β : ℤ} (h : α ≠ β) :
    ∃ K : ℚ, K ≠ 0 ∧ ∃ g : ℕ, 0 < g ∧
      twoNorm ((2 : ℚ) ^ α * 2 ^ α + 2 ^ β * 2 ^ β) = K ∧
      twoNorm ((2 : ℚ) ^ α * 2 ^ β + 2 ^ β * 2 ^ α) = K * (2⁻¹ : ℚ) ^ g := by
  have key : ∀ a b : ℤ, a < b → ∃ K : ℚ, K ≠ 0 ∧ ∃ g : ℕ, 0 < g ∧
      twoNorm ((2 : ℚ) ^ a * 2 ^ a + 2 ^ b * 2 ^ b) = K ∧
      twoNorm ((2 : ℚ) ^ a * 2 ^ b + 2 ^ b * 2 ^ a) = K * (2⁻¹ : ℚ) ^ g := by
    intro a b hab
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + ((n + 1 : ℕ) : ℤ) := ⟨(b - a - 1).toNat, by omega⟩
    have split : (2 : ℚ) ^ (a + ((n + 1 : ℕ) : ℤ)) = 2 ^ a * 2 ^ (n + 1) := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast]
    have four : (4 : ℚ) ^ (n + 1) = (2 ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
    refine ⟨(2⁻¹ : ℚ) ^ a * (2⁻¹ : ℚ) ^ a, mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ (by norm_num)), n + 2, by omega, ?_, ?_⟩
    · have eq : (2 : ℚ) ^ a * 2 ^ a + 2 ^ (a + ((n + 1 : ℕ) : ℤ)) * 2 ^ (a + ((n + 1 : ℕ) : ℤ)) =
          2 ^ a * 2 ^ a * (1 + 4 ^ (n + 1)) := by
        rw [split, four]; ring
      rw [eq, map_mul, map_mul, twoNorm_one_add_four_pow (by omega), twoNorm_two_zpow, mul_one]
    · have eq : (2 : ℚ) ^ a * 2 ^ (a + ((n + 1 : ℕ) : ℤ)) + 2 ^ (a + ((n + 1 : ℕ) : ℤ)) * 2 ^ a =
          2 ^ a * 2 ^ a * 2 ^ (n + 2) := by
        rw [split]; ring
      rw [eq, map_mul, map_mul, map_pow, twoNorm_two_zpow, twoNorm_two]
  rcases lt_or_gt_of_ne h with lt | gt
  · exact key α β lt
  · obtain ⟨K, hK, g, hg, e1, e2⟩ := key β α gt
    exact ⟨K, hK, g, hg, by rw [add_comm]; exact e1, by rw [add_comm]; exact e2⟩

end SymPlGH.Structure
