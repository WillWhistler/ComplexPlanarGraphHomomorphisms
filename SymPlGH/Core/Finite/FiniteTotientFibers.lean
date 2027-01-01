module

public import Mathlib

/-!
# Finiteness of bounded totient fibers

The finite-density argument for a linear algebraic group over a number
field needs a common exponent for torsion matrices of fixed dimension.
Their eigenvalue orders have bounded Euler totient, so this elementary
finite fiber theorem is the arithmetic part of that argument.
-/

@[expose] public section

namespace SymPlGH

private theorem totient_prime_pow_succ_gt
    {p : ℕ} (hp : p.Prime) (bound : ℕ) :
    bound < Nat.totient (p ^ (bound + 1)) := by
  rw [Nat.totient_prime_pow_succ hp]
  have hpow : 2 ^ bound ≤ p ^ bound := by
    gcongr
    exact hp.two_le
  have hprev : 1 ≤ p - 1 := by
    have := hp.two_le
    omega
  calc
    bound < 2 ^ bound := Nat.lt_two_pow_self
    _ ≤ p ^ bound := hpow
    _ = p ^ bound * 1 := by simp
    _ ≤ p ^ bound * (p - 1) := Nat.mul_le_mul_left _ hprev

/-- The exponent of a prime factor of `n` is at most a bound on
`φ(n)`. The generous bound avoids logarithms in the finite-fiber proof. -/
theorem factorization_le_of_totient_le
    {n bound p : ℕ} (hn : 0 < n)
    (hbound : Nat.totient n ≤ bound)
    (hp : p.Prime) :
    n.factorization p ≤ bound := by
  by_contra hlarge
  have hpow : p ^ (bound + 1) ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mpr (by omega)
  have htotient_dvd := Nat.totient_dvd_of_dvd hpow
  have hle : Nat.totient (p ^ (bound + 1)) ≤ bound :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hn) htotient_dvd).trans hbound
  exact (not_le_of_gt (totient_prime_pow_succ_gt hp bound)) hle

/-- Every prime dividing `n` is at most one plus any bound on `φ(n)`. -/
theorem prime_le_succ_of_dvd_totient_le
    {n bound p : ℕ} (hn : 0 < n)
    (hbound : Nat.totient n ≤ bound)
    (hp : p.Prime) (hdiv : p ∣ n) :
    p ≤ bound + 1 := by
  have htotient_dvd := Nat.totient_dvd_of_dvd hdiv
  have hle : Nat.totient p ≤ bound :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr hn) htotient_dvd).trans hbound
  rw [Nat.totient_prime hp] at hle
  omega

/-- A fixed finite-support exponent vector that contains the prime
factorization of every positive integer with `φ(n) ≤ bound`. -/
noncomputable def boundedTotientFactorization (bound : ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range (bound + 2))
    (fun p => if p.Prime ∧ p < bound + 2 then bound else 0)
    (by
      intro p hp
      by_cases h : p.Prime ∧ p < bound + 2
      · exact Finset.mem_range.mpr h.2
      · simp [h] at hp)

/-- Numbers with bounded totient have factorisation bounded by the common factorisation. -/
theorem factorization_le_boundedTotientFactorization
    {n bound : ℕ} (hn : 0 < n)
    (hbound : Nat.totient n ≤ bound) :
    n.factorization ≤ boundedTotientFactorization bound := by
  intro p
  by_cases hzero : n.factorization p = 0
  · simp [hzero]
  have hp : p.Prime := by
    by_contra hnot
    exact hzero (Nat.factorization_eq_zero_of_not_prime n hnot)
  have hdiv : p ∣ n := by
    by_contra hnot
    exact hzero (Nat.factorization_eq_zero_of_not_dvd hnot)
  have hpbound : p < bound + 2 := by
    have := prime_le_succ_of_dvd_totient_le hn hbound hp hdiv
    omega
  have hkbound := factorization_le_of_totient_le hn hbound hp
  simpa [boundedTotientFactorization, Finsupp.onFinset_apply,
    hp, hpbound] using hkbound

/-- A common multiple of every positive integer with bounded totient. -/
noncomputable def boundedTotientCommonExponent (bound : ℕ) : ℕ :=
  (boundedTotientFactorization bound).prod (fun p exponent => p ^ exponent)

/-- The common exponent for bounded totient values is positive. -/
theorem boundedTotientCommonExponent_pos (bound : ℕ) :
    0 < boundedTotientCommonExponent bound := by
    apply Nat.pos_of_ne_zero
    change (boundedTotientFactorization bound).prod
      (fun p exponent => p ^ exponent) ≠ 0
    apply Finsupp.prod_ne_zero_iff.mpr
    intro p hp
    have hpnonzero : boundedTotientFactorization bound p ≠ 0 :=
      Finsupp.mem_support_iff.mp hp
    have hprime : p.Prime := by
      have hcondition : p.Prime ∧ p < bound + 2 := by
        by_contra hnot
        simp [boundedTotientFactorization,
          Finsupp.onFinset_apply, hnot] at hpnonzero
      exact hcondition.1
    exact pow_ne_zero _ hprime.ne_zero

/-- Every `n` with `φ(n)` at most the bound divides the common exponent. -/
theorem dvd_boundedTotientCommonExponent
    {n bound : ℕ} (hn : 0 < n)
    (hbound : Nat.totient n ≤ bound) :
    n ∣ boundedTotientCommonExponent bound := by
  exact Nat.dvd_prod_pow_of_factorization_le hn.ne'
    (factorization_le_boundedTotientFactorization hn hbound)

end SymPlGH
