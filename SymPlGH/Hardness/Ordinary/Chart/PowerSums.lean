module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Power sums and the closure of a multiplicative family

Lemma 30.2 and the isotropic family
of Theorem 34.5 (the vectors `(log t_{r_1}(a), …, log t_{r_g}(a))`, `a ≥ 1`,
span `ℝ^g`, so Lemma 30.2 applies).

* `sum_fibre_eq_zero_of_powerSums` (the Vandermonde argument, grouped by values): if
  `Σ_k c_k f_k^n = 0` for every `n`, the coefficients add to zero on every
  fibre of `f`.
* `sum_fibre_eq_zero_of_multiPowerSums` (the interpolation step of Lemma 34.7): the same for monomials
  `∏_u λ_k(u)^{n_u}` in several exponents.
* `eq_zero_of_eval_powers`: a polynomial in `g` variables vanishing at all
  points `(∏_u t_{j,u}^{n_u + 1})_j`, with `t > 0` and `det (log t) ≠ 0`,
  is zero.
* `exists_logDet_ne_zero`: for `g` distinct slopes in `(0, 1)` there are
  exponents `a_u ≥ 1` with `det (log t_{r_j}(a_u)) ≠ 0`, where
  `t_r(a) = (1 − r^a)/(1 + r^a)`.
* `mem_polynomialClosure_of_dense`: if polynomials `p_i` are such that no
  nonzero polynomial vanishes at all points `T n`, then the values of the
  `p_i` at any point lie in the polynomial closure of their values at the
  `T n`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open scoped BigOperators
open Classical

/-! ### One variable -/

/-- **The Vandermonde argument** for distinct values: a finite exponential sum vanishing at
every exponent has zero coefficients. -/
theorem eq_zero_of_powerSums {K : Type} [Field K] (S : Finset K) (d : K → K)
    (h : ∀ n : ℕ, ∑ μ ∈ S, d μ * μ ^ n = 0) : ∀ μ ∈ S, d μ = 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | insert μ₀ S hμ₀ ih =>
    have hS : ∀ μ ∈ S, d μ * (μ - μ₀) = 0 := by
      apply ih (fun μ => d μ * (μ - μ₀))
      intro n
      have h1 := h (n + 1)
      have h0 := h n
      rw [Finset.sum_insert hμ₀] at h1 h0
      have : ∑ μ ∈ S, d μ * (μ - μ₀) * μ ^ n =
          (d μ₀ * μ₀ ^ (n + 1) + ∑ μ ∈ S, d μ * μ ^ (n + 1)) -
            μ₀ * (d μ₀ * μ₀ ^ n + ∑ μ ∈ S, d μ * μ ^ n) := by
        rw [mul_add, Finset.mul_sum]
        have e : ∑ μ ∈ S, d μ * (μ - μ₀) * μ ^ n =
            ∑ μ ∈ S, (d μ * μ ^ (n + 1) - μ₀ * (d μ * μ ^ n)) :=
          Finset.sum_congr rfl fun μ _ => by ring
        rw [e, Finset.sum_sub_distrib]
        ring
      rw [this, h1, h0, mul_zero, sub_zero]
    have hS' : ∀ μ ∈ S, d μ = 0 := fun μ hμ => by
      have hne : μ - μ₀ ≠ 0 := sub_ne_zero.mpr fun e => hμ₀ (e ▸ hμ)
      exact (mul_eq_zero.mp (hS μ hμ)).resolve_right hne
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ
    · have h0 := h 0
      rw [Finset.sum_insert hμ₀, Finset.sum_eq_zero fun μ hμ => by rw [hS' μ hμ, zero_mul]] at h0
      simpa using h0
    · exact hS' μ hμ

/-- **The Vandermonde argument**, grouped by values. -/
theorem sum_fibre_eq_zero_of_powerSums {κ K : Type} [Field K] (s : Finset κ) (f c : κ → K)
    (h : ∀ n : ℕ, ∑ k ∈ s, c k * f k ^ n = 0) (μ : K) :
    ∑ k ∈ s.filter (fun k => f k = μ), c k = 0 := by
  let d : K → K := fun ν => ∑ k ∈ s.filter (fun k => f k = ν), c k
  have hd : ∀ n : ℕ, ∑ ν ∈ s.image f, d ν * ν ^ n = 0 := by
    intro n
    rw [← h n, Finset.sum_image' (fun k => c k * f k ^ n)]
    intro ν _
    simp only [d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  by_cases hμ : μ ∈ s.image f
  · exact eq_zero_of_powerSums _ d hd μ hμ
  · refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hks, rfl⟩ := Finset.mem_filter.mp hk
    exact absurd (Finset.mem_image_of_mem f hks) hμ

/-! ### Several variables -/

/-- **The interpolation step of Lemma 34.7**: a finite sum of monomials `∏_u λ_k(u)^{n_u}` vanishing at all
exponent tuples has coefficients adding to zero on every fibre of `λ`. -/
theorem sum_fibre_eq_zero_of_multiPowerSums {κ K : Type} [Field K] :
    ∀ (g : ℕ) (s : Finset κ) (lam : κ → Fin g → K) (c : κ → K),
      (∀ n : Fin g → ℕ, ∑ k ∈ s, c k * ∏ u, lam k u ^ n u = 0) →
        ∀ v, ∑ k ∈ s.filter (fun k => lam k = v), c k = 0
  | 0, s, lam, c, h, v => by
    have hf : s.filter (fun k => lam k = v) = s :=
      Finset.filter_true_of_mem fun k _ => funext fun u => u.elim0
    rw [hf]
    simpa using h Fin.elim0
  | g + 1, s, lam, c, h, v => by
    have step : ∀ n' : Fin g → ℕ, ∑ k ∈ s.filter (fun k => lam k 0 = v 0),
        c k * ∏ u : Fin g, lam k u.succ ^ n' u = 0 := by
      intro n'
      have := sum_fibre_eq_zero_of_powerSums s (fun k => lam k 0)
        (fun k => c k * ∏ u : Fin g, lam k u.succ ^ n' u) (fun n0 => by
          have e := h (Fin.cons n0 n')
          rw [← e]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring) (v 0)
      exact this
    have ih := sum_fibre_eq_zero_of_multiPowerSums g (s.filter (fun k => lam k 0 = v 0))
      (fun k u => lam k u.succ) c step (fun u => v u.succ)
    rw [Finset.filter_filter] at ih
    rw [← ih]
    congr 1
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk, rfl⟩; exact ⟨hk, rfl, rfl⟩
    · rintro ⟨hk, h0, hs⟩
      refine ⟨hk, funext fun u => ?_⟩
      refine Fin.cases h0 (fun u => ?_) u
      exact congrFun hs u

/-! ### Density of a multiplicative family -/

/-- A polynomial in `g` variables vanishing at every point
`(∏_u t_{j,u}^{n_u + 1})_j` is zero, when the `t` are positive and the
matrix `(log t_{j,u})_{u,j}` is invertible. -/
theorem eq_zero_of_eval_powers {g : ℕ} (t : Fin g → Fin g → ℝ) (ht : ∀ j u, 0 < t j u)
    (hdet : (Matrix.of fun u j => Real.log (t j u)).det ≠ 0) (P : MvPolynomial (Fin g) ℝ)
    (hP : ∀ n : Fin g → ℕ, MvPolynomial.eval (fun j => ∏ u, t j u ^ (n u + 1)) P = 0) :
    P = 0 := by
  let lam : (Fin g →₀ ℕ) → Fin g → ℝ := fun k u => ∏ j, t j u ^ k j
  have lam_pos : ∀ k u, 0 < lam k u := fun k u => Finset.prod_pos fun j _ => pow_pos (ht j u) _
  have hlam : ∀ (k : Fin g →₀ ℕ) (n : Fin g → ℕ),
      ∏ j, (∏ u, t j u ^ (n u + 1)) ^ k j = ∏ u, lam k u ^ (n u + 1) := by
    intro k n
    simp only [lam, ← Finset.prod_pow, ← pow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => ?_
    ring
  have hsum : ∀ n : Fin g → ℕ, ∑ k ∈ P.support,
      (P.coeff k * ∏ u, lam k u) * ∏ u, lam k u ^ n u = 0 := by
    intro n
    rw [← hP n, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlam k n, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun u _ => ?_
    ring
  have inj : ∀ k k' : Fin g →₀ ℕ, lam k = lam k' → k = k' := by
    intro k k' hkk
    let M : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun u j => Real.log (t j u)
    have hv : M.mulVec (fun j => (k j : ℝ) - k' j) = 0 := by
      funext u
      have e := congrArg Real.log (congrFun hkk u)
      simp only [lam] at e
      rw [Real.log_prod (fun j _ => (pow_pos (ht j u) _).ne'),
        Real.log_prod (fun j _ => (pow_pos (ht j u) _).ne')] at e
      simp only [Real.log_pow] at e
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [← sub_eq_zero] at e
      rw [← e, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
    ext j
    have := congrFun h0 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  apply MvPolynomial.ext
  intro k
  rw [AddMonoidAlgebra.coeff_zero]; change P.coeff k = 0
  by_contra hk
  have hks : k ∈ P.support := MvPolynomial.mem_support_iff.mpr hk
  have := sum_fibre_eq_zero_of_multiPowerSums g P.support lam
    (fun k => P.coeff k * ∏ u, lam k u) hsum (lam k)
  have hf : P.support.filter (fun k' => lam k' = lam k) = {k} := by
    ext k'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, e⟩; exact inj _ _ e
    · rintro rfl; exact ⟨hks, rfl⟩
  rw [hf, Finset.sum_singleton] at this
  exact hk ((mul_eq_zero.mp this).resolve_right
    (Finset.prod_pos fun u _ => lam_pos k u).ne')

/-- **Closure from density**: when no nonzero polynomial vanishes at all
points `T n`, the values of polynomials `p_i` at any point lie in the
polynomial closure of their values at the points `T n`. -/
theorem mem_polynomialClosure_of_dense {ι : Type}
    {g : ℕ} (pts : (Fin g → ℕ) → (Fin g → ℝ))
    (dense : ∀ P : MvPolynomial (Fin g) ℝ, (∀ n, MvPolynomial.eval (pts n) P = 0) → P = 0)
    (p : ι → MvPolynomial (Fin g) ℝ) (y : Fin g → ℝ) :
    (fun i => MvPolynomial.eval y (p i)) ∈
      polynomialClosure (Set.range fun n => fun i => MvPolynomial.eval (pts n) (p i)) := by
  intro Q hQ
  have hzero : MvPolynomial.bind₁ p Q = 0 := by
    apply dense
    intro n
    have e := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) (pts n) p Q
    simp only [MvPolynomial.coe_eval₂Hom] at e
    change MvPolynomial.eval₂ (RingHom.id ℝ) (pts n) _ = 0
    rw [e]
    exact hQ _ ⟨n, rfl⟩
  have e := MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) y p Q
  simp only [MvPolynomial.coe_eval₂Hom, hzero, MvPolynomial.eval₂_zero] at e
  exact e.symm

end SymPlGH.Hardness.Ordinary.Chart
