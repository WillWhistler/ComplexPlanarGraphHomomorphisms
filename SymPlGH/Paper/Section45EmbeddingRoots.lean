module

public import SymPlGH.Paper.RootSeparation
/-!
# The roots of the polynomials of Lemma 45.3

Let `q₀, …, q_N` be integers with `q_N = 1` and `|q_i| ≤ C(N, i) Λ^(N-i)` for every `i ≤ N`, with
`Λ ≥ 1`, and let `Q = ∑ q_i X^i`.

* Every complex root of `Q` has absolute value at most `4 N Λ` (`norm_le_of_coeffBound`): at a
  root `z` with `|z| > 4NΛ` one would have `2 |z|^N ≤ (|z| + Λ)^N`, while
  `(1 + Λ/|z|)^N ≤ 1 / (1 - NΛ/|z|) < 2`.
* For a positive integer `r` the polynomial `P(x) = Q(2rx)` has integer coefficients
  `q_i (2r)^i`, whose absolute values have a sum of at most `(2r + Λ)^N` (`sum_abs_le`), and two
  different real roots `x`, `x'` of `P` satisfy `(2r)² (x - x')² (8NΛ)^(N(N-1)) ≥ 1`
  (`one_le_sep`), by the separation of the roots of the monic polynomial `Q`.
-/

@[expose] public section

open Polynomial

namespace SymPlGH.Paper.EmbeddingBound

/-- The coefficient bound of the polynomials of Lemma 45.3. -/
def CoeffBound (q : ℕ → ℤ) (N : ℕ) (Λ : ℕ) : Prop :=
  q N = 1 ∧ ∀ i ≤ N, (q i).natAbs ≤ N.choose i * Λ ^ (N - i)

/-- The monic polynomial `X^N + ∑_{i<N} q_i X^i`. -/
noncomputable def monicOf (q : ℕ → ℤ) (N : ℕ) : ℤ[X] :=
  X ^ N + ∑ i : Fin N, C (q i) * X ^ (i : ℕ)

theorem monicOf_monic (q : ℕ → ℤ) (N : ℕ) : (monicOf q N).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem monicOf_natDegree (q : ℕ → ℤ) (N : ℕ) : (monicOf q N).natDegree = N := by
  unfold monicOf
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt _

theorem aeval_monicOf (q : ℕ → ℤ) (N : ℕ) (hN : q N = 1) (z : ℂ) :
    aeval z (monicOf q N) = ∑ i ∈ Finset.range (N + 1), (q i : ℂ) * z ^ i := by
  rw [Finset.sum_range_succ, hN, Int.cast_one, one_mul, add_comm]
  simp only [monicOf, map_add, map_pow, aeval_X, map_sum, map_mul, eq_intCast, map_intCast]
  rw [Fin.sum_univ_eq_sum_range (fun i => (q i : ℂ) * z ^ i)]

/-- `(1 + x)^N ≤ 4/3` for `0 ≤ x` and `N x ≤ 1/4`. -/
theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) (hNx : N * x ≤ 1 / 4) :
    (1 + x) ^ N ≤ 4 / 3 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    norm_num
  have hx1 : x ≤ 1 / 4 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast h
    nlinarith
  have hb : 1 + N * (-x) ≤ (1 + -x) ^ N := one_add_mul_le_pow (by linarith) N
  have h1 : (3 : ℝ) / 4 ≤ (1 - x) ^ N := by
    have : 1 + -x = 1 - x := by ring
    rw [this] at hb
    linarith
  have h2 : (1 + x) ^ N * (1 - x) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀
    · nlinarith
    · nlinarith
  have hpos : (0 : ℝ) ≤ (1 + x) ^ N := pow_nonneg (by linarith) N
  nlinarith

/-- **The root bound.** -/
theorem norm_le_of_coeffBound {q : ℕ → ℤ} {N Λ : ℕ} (hq : CoeffBound q N Λ) (hΛ : 1 ≤ Λ) {z : ℂ}
    (hz : ∑ i ∈ Finset.range (N + 1), (q i : ℂ) * z ^ i = 0) : ‖z‖ ≤ 4 * N * Λ := by
  by_contra hcon
  push Not at hcon
  set t := ‖z‖ with ht
  have hΛ' : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have ht0 : 0 < t := lt_of_le_of_lt (by positivity) hcon
  -- `t^N ≤ (t + Λ)^N - t^N`
  have hzN : z ^ N = -∑ i ∈ Finset.range N, (q i : ℂ) * z ^ i := by
    rw [Finset.sum_range_succ, hq.1] at hz
    push_cast at hz
    linear_combination hz
  have hle : t ^ N ≤ ∑ i ∈ Finset.range N, (N.choose i : ℝ) * (Λ : ℝ) ^ (N - i) * t ^ i := by
    have := congrArg norm hzN
    rw [norm_pow, norm_neg] at this
    rw [← ht] at this
    rw [this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow, ← ht, Complex.norm_intCast]
    have hb := hq.2 i (Finset.mem_range.1 hi).le
    have : |(q i : ℝ)| ≤ (N.choose i : ℝ) * (Λ : ℝ) ^ (N - i) := by
      have h1 : ((q i).natAbs : ℝ) ≤ (N.choose i : ℝ) * (Λ : ℝ) ^ (N - i) := by exact_mod_cast hb
      rwa [Nat.cast_natAbs, Int.cast_abs] at h1
    exact mul_le_mul_of_nonneg_right this (pow_nonneg ht0.le _)
  have hbin : (t + Λ) ^ N = ∑ i ∈ Finset.range N, (N.choose i : ℝ) * (Λ : ℝ) ^ (N - i) * t ^ i +
      t ^ N := by
    rw [add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self]
    push_cast
    rw [mul_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : 2 * t ^ N ≤ (t + Λ) ^ N := by rw [hbin]; linarith
  -- but `(1 + Λ/t)^N ≤ 4/3`
  have hx : 0 ≤ (Λ : ℝ) / t := by positivity
  have hNx : (N : ℝ) * (Λ / t) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ ht0]
    nlinarith
  have h3 := one_add_pow_le hx N hNx
  have h4 : (t + Λ) ^ N = t ^ N * (1 + Λ / t) ^ N := by
    rw [← mul_pow]
    congr 1
    field_simp
  have htN : 0 < t ^ N := pow_pos ht0 N
  rw [h4] at h2
  nlinarith

/-- `P(x) = Q(2rx)` as a sum. -/
theorem sum_scaled (q : ℕ → ℤ) (N r : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (N + 1), ((q i * (2 * r : ℤ) ^ i : ℤ) : ℝ) * x ^ i =
      ∑ i ∈ Finset.range (N + 1), (q i : ℝ) * (2 * r * x) ^ i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- **The coefficients of `P`.** -/
theorem sum_abs_le {q : ℕ → ℤ} {N Λ : ℕ} (hq : CoeffBound q N Λ) (r : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (q i * (2 * r : ℤ) ^ i).natAbs ≤ (2 * r + Λ) ^ N := by
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Int.natAbs_mul, Int.natAbs_pow]
  have : (2 * (r : ℤ)).natAbs = 2 * r := by omega
  rw [this]
  calc (q i).natAbs * (2 * r) ^ i ≤ N.choose i * Λ ^ (N - i) * (2 * r) ^ i :=
        Nat.mul_le_mul_right _ (hq.2 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    _ = (2 * r) ^ i * Λ ^ (N - i) * N.choose i := by ring

/-- **Two different real roots of `P`** are far apart. -/
theorem one_le_sep {q : ℕ → ℤ} {N Λ : ℕ} (hq : CoeffBound q N Λ) (hΛ : 1 ≤ Λ) {r : ℕ}
    (hr : 0 < r) {x x' : ℝ}
    (hx : ∑ i ∈ Finset.range (N + 1), (q i : ℝ) * (2 * r * x) ^ i = 0)
    (hx' : ∑ i ∈ Finset.range (N + 1), (q i : ℝ) * (2 * r * x') ^ i = 0) (hne : x ≠ x') :
    1 ≤ (2 * r) ^ 2 * (x - x') ^ 2 * (8 * N * Λ) ^ (N * (N - 1)) := by
  have hcx : ∀ y : ℝ, (∑ i ∈ Finset.range (N + 1), (q i : ℝ) * (2 * r * y) ^ i = 0) →
      aeval ((2 * r * y : ℝ) : ℂ) (monicOf q N) = 0 := by
    intro y hy
    rw [aeval_monicOf q N hq.1]
    have := congrArg (fun u : ℝ => (u : ℂ)) hy
    push_cast at this ⊢
    exact this
  have hroot : ∀ z : ℂ, aeval z (monicOf q N) = 0 → ‖z‖ ≤ 4 * N * Λ := fun z hz =>
    norm_le_of_coeffBound hq hΛ (by rwa [aeval_monicOf q N hq.1] at hz)
  -- `N ≥ 1`: the polynomial has a root
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      simp [hq.1] at hx
    · exact h0
  have hR : (1 : ℝ) ≤ 2 * (4 * N * Λ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
    nlinarith
  have hsep := RootSeparation.one_le_norm_sub_sq_mul (monicOf_monic q N) hR hroot (hcx x hx)
    (hcx x' hx') (by
      intro h
      apply hne
      have h' : (2 * r * x : ℝ) = 2 * r * x' := by exact_mod_cast h
      have : (2 * r : ℝ) ≠ 0 := by positivity
      exact mul_left_cancel₀ this h')
  rw [monicOf_natDegree] at hsep
  have hn : ‖((2 * r * x : ℝ) : ℂ) - ((2 * r * x' : ℝ) : ℂ)‖ ^ 2 = (2 * r) ^ 2 * (x - x') ^ 2 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hn] at hsep
  calc (1 : ℝ) ≤ (2 * r) ^ 2 * (x - x') ^ 2 * (2 * (4 * N * Λ)) ^ (N * (N - 1)) := hsep
    _ = (2 * r) ^ 2 * (x - x') ^ 2 * (8 * N * Λ) ^ (N * (N - 1)) := by ring

end SymPlGH.Paper.EmbeddingBound
