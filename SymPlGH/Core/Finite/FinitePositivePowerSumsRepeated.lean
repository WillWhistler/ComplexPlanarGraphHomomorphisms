module

public import SymPlGH.Core.Finite.FinitePositivePowerSums

/-!
# Positive power sums with repeated bases

The eventual-nonvanishing theorem for power sums uses distinct positive
bases. Group equal bases by their real value, retaining the sum of their
complex coefficients. A nonzero sum at exponent zero guarantees a
nonzero grouped coefficient, so the distinct-base theorem applies.
-/

@[expose] public section

namespace SymPlGH.BridgeKernel

open scoped BigOperators
open Filter

variable {ι : Type*} [Fintype ι]

/-- A finite positive-base power sum that is nonzero at exponent zero
is nonzero at all sufficiently large exponents, even when some bases
repeat. -/
theorem finite_positive_power_sum_eventually_ne_zero_of_sum_ne_zero
    (base : ι → ℝ) (σ : ι → ℂ)
    (hpos : ∀ i, 0 < base i)
    (hsum : (∑ i, σ i) ≠ 0) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i, ((base i : ℂ) ^ n) * σ i) ≠ 0 := by
  classical
  let s : Finset ℝ := Finset.univ.image base
  let coeff : ℝ → ℂ := fun x => ∑ i ∈ Finset.univ with base i = x, σ i
  have hcoeff : (∑ x ∈ s, coeff x) = ∑ i, σ i := by
    exact Finset.sum_fiberwise_of_maps_to
      (by intro i _; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      σ
  have hnonzero : ∃ x ∈ s, coeff x ≠ 0 := by
    by_contra h
    have hz : ∀ x ∈ s, coeff x = 0 := by
      intro x hx
      by_contra hne
      exact h ⟨x, hx, hne⟩
    have : (∑ x ∈ s, coeff x) = 0 :=
      Finset.sum_eq_zero (fun x hx => hz x hx)
    exact hsum (hcoeff.symm.trans this)
  have hp : ∀ x ∈ s, 0 < x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpos i
  have htail := finite_distinct_positive_power_sum_eventually_ne_zero
    s id coeff hp (by intro i _ j _ h; exact h) hnonzero
  have hpow (n : ℕ) :
      (∑ i, ((base i : ℂ) ^ n) * σ i) =
        ∑ x ∈ s, (x : ℂ) ^ n * coeff x := by
    symm
    calc
      (∑ x ∈ s, (x : ℂ) ^ n * coeff x) =
          ∑ x ∈ s, ∑ i ∈ Finset.univ with base i = x,
            ((base i : ℂ) ^ n) * σ i := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [coeff]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hix : base i = x := (Finset.mem_filter.mp hi).2
        rw [hix]
      _ = ∑ i, ((base i : ℂ) ^ n) * σ i := by
        exact Finset.sum_fiberwise_of_maps_to
          (by intro i _; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          (fun i => ((base i : ℂ) ^ n) * σ i)
  filter_upwards [htail] with n hn
  exact hpow n ▸ hn

/-- If a finite positive-base power sum vanishes at infinitely many
natural exponents, it vanishes at every exponent. Equal bases are
allowed. -/
theorem finite_positive_power_sum_all_zero_of_infinite_zeros
    (base : ι → ℝ) (σ : ι → ℂ)
    (hpos : ∀ i, 0 < base i)
    (hinf : Set.Infinite
      {n : ℕ | (∑ i, ((base i : ℂ) ^ n) * σ i) = 0})
    (n : ℕ) :
    (∑ i, ((base i : ℂ) ^ n) * σ i) = 0 := by
  by_contra hne
  let τ : ι → ℂ := fun i => ((base i : ℂ) ^ n) * σ i
  have htail := finite_positive_power_sum_eventually_ne_zero_of_sum_ne_zero
    base τ hpos hne
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 htail
  obtain ⟨k, hk, hklarge⟩ := hinf.exists_gt (J + n)
  have hnle : n ≤ k := by omega
  let q := k - n
  have hq : J ≤ q := by omega
  have heq : k = q + n := by omega
  have hnonzero := hJ q hq
  have hsum : (∑ i, ((base i : ℂ) ^ k) * σ i) =
      ∑ i, ((base i : ℂ) ^ q) * τ i := by
    rw [heq]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [τ]
    rw [pow_add]
    ring
  exact hnonzero (hsum ▸ hk)

end SymPlGH.BridgeKernel
