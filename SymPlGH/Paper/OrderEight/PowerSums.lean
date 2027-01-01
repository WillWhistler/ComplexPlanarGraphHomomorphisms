module

public import Mathlib

/-!
# Power sums determine a family of complex numbers

If two families `f, g : σ → ℂ` over a finite index set of size `n` have the same power sums
`∑ f(i)^k = ∑ g(i)^k` for `1 ≤ k ≤ n`, then by Newton's identities they have the same elementary
symmetric functions, hence the same polynomial `∏ (X - f(i)) = ∏ (X - g(i))`, and every value
`f(i)` is a value of `g`. This is the step of Section 50.6 of the paper that reads the entries of a
matrix, as a multiset, off its values on bundles of parallel edges and on a vertex with loops.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open Polynomial Finset

variable {σ : Type} [Fintype σ]

theorem aeval_psum (f : σ → ℂ) (k : ℕ) :
    MvPolynomial.aeval f (MvPolynomial.psum σ ℂ k) = ∑ i, f i ^ k := by
  simp [MvPolynomial.psum, map_sum, map_pow]

/-- **Newton's identities, evaluated**: equal power sums of the orders `1, …, n` give equal
elementary symmetric functions. -/
theorem esymm_eq_of_sum_pow_eq (f g : σ → ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → ∑ i, f i ^ k = ∑ i, g i ^ k) (k : ℕ) :
    (univ.val.map f).esymm k = (univ.val.map g).esymm k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    by_cases hkn : Fintype.card σ < k
    · have hz : ∀ φ : σ → ℂ, (univ.val.map φ).esymm k = 0 := by
        intro φ
        rw [Multiset.esymm, Multiset.powersetCard_eq_empty]
        · simp
        · simpa using hkn
      rw [hz, hz]
    push Not at hkn
    have hN : ∀ φ : σ → ℂ, (k : ℂ) * (univ.val.map φ).esymm k = (-1) ^ (k + 1) *
        ∑ a ∈ antidiagonal k with a.1 < k,
          (-1) ^ a.1 * (univ.val.map φ).esymm a.1 * ∑ i, φ i ^ a.2 := by
      intro φ
      have := congrArg (MvPolynomial.aeval φ) (MvPolynomial.mul_esymm_eq_sum σ ℂ k)
      simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, aeval_psum] using this
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    refine mul_left_cancel₀ hk0 ?_
    rw [hN f, hN g]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
    rw [ih a.1 ha.2, h a.2 (by omega) (by omega)]

/-- Equal power sums of the orders `1, …, n` give the same polynomial `∏ (X - f(i))`. -/
theorem prod_X_sub_C_eq_of_sum_pow_eq (f g : σ → ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → ∑ i, f i ^ k = ∑ i, g i ^ k) :
    ∏ i, (X - C (f i)) = ∏ i, (X - C (g i)) := by
  have hprod : ∀ φ : σ → ℂ, ∏ i, (X - C (φ i)) =
      ∑ j ∈ range (Fintype.card σ + 1),
        (-1) ^ j * (C ((univ.val.map φ).esymm j) * X ^ (Fintype.card σ - j)) := by
    intro φ
    have := Multiset.prod_X_sub_X_eq_sum_esymm (univ.val.map φ)
    rw [Multiset.map_map, Multiset.card_map] at this
    rw [Finset.prod_eq_multiset_prod]
    simpa using this
  rw [hprod f, hprod g]
  simp only [esymm_eq_of_sum_pow_eq f g h]

/-- **Power sums determine the values**: if `∑ f(i)^k = ∑ g(i)^k` for `1 ≤ k ≤ n`, where `n` is
the size of the index set, then every value of `f` is a value of `g`. -/
theorem exists_eq_of_sum_pow_eq (f g : σ → ℂ)
    (h : ∀ k, 1 ≤ k → k ≤ Fintype.card σ → ∑ i, f i ^ k = ∑ i, g i ^ k) (i : σ) :
    ∃ j, f i = g j := by
  have h0 : (∏ j, (X - C (g j))).eval (f i) = 0 := by
    rw [← prod_X_sub_C_eq_of_sum_pow_eq f g h, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [eval_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨j, -, hj⟩ := h0
  exact ⟨j, by simpa [sub_eq_zero] using hj⟩

end SymPlGH.Paper.OrderEight
