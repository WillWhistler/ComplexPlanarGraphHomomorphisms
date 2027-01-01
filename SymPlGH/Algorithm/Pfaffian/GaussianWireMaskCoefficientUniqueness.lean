module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireCoefficientSlice

/-!
# Uniqueness of squarefree wire-mask coefficients

For any finite wire set, independently variable cup weights determine
every coefficient in a squarefree mask expansion. Evaluating at the
zero-one indicator of a subset gives its subset sum; strong induction
then recovers each coefficient. This is the coefficientwise bridge
needed to iterate the first-cup slice, independent of any mode-order
or Koszul sign convention.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open Finset
open scoped Classical

/-- The squarefree monomial of a mask: the product of the weights of its members. -/
def wireMaskMonomial
    {K α : Type} [CommMonoid K]
    (weight : α → K) (mask : Finset α) : K :=
  ∏ pair ∈ mask, weight pair

/-- The wire mask monomial of the indicator weights of `support` is one if the mask lies in
    `support` and zero otherwise. -/
theorem wireMaskMonomial_indicator
    {K α : Type} [CommMonoidWithZero K]
    [DecidableEq α]
    (support mask : Finset α) :
    wireMaskMonomial
        (fun pair => if pair ∈ support then (1 : K) else 0)
        mask =
      if mask ⊆ support then 1 else 0 := by
  by_cases hsub : mask ⊆ support
  · rw [ite_eq_left hsub]
    apply Finset.prod_eq_one
    intro pair hpair
    simp [hsub hpair]
  · rw [ite_eq_right hsub]
    obtain ⟨pair, hpair, hnot⟩ := Finset.not_subset.mp hsub
    exact Finset.prod_eq_zero hpair (by
      simp [hnot])

/-- Equality of squarefree mask polynomials for all independent
weights forces equality of every individual mask coefficient. -/
theorem wireMaskCoefficients_unique
    {K α : Type} [Field K]
    [Fintype α] [DecidableEq α]
    (first second : Finset α → K)
    (hpolynomial : ∀ weight : α → K,
      (∑ mask : Finset α,
        wireMaskMonomial weight mask * first mask) =
      ∑ mask : Finset α,
        wireMaskMonomial weight mask * second mask) :
    ∀ mask : Finset α, first mask = second mask := by
  have hsubset (support : Finset α) :
      (∑ mask ∈ support.powerset, first mask) =
        ∑ mask ∈ support.powerset, second mask := by
    have h := hpolynomial
      (fun pair => if pair ∈ support then (1 : K) else 0)
    simp_rw [wireMaskMonomial_indicator] at h
    simp only [ite_mul, one_mul, zero_mul] at h
    have hfilter :
        (Finset.univ.filter
          (fun mask : Finset α => mask ⊆ support)) =
          support.powerset := by
      ext mask
      simp
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      hfilter] at h
    exact h
  intro mask
  refine Finset.strongInductionOn
    (p := fun s => first s = second s) mask ?_
  intro mask ih
  have hdiff :
        (∑ submask ∈ mask.powerset,
          (first submask - second submask)) = 0 := by
      rw [Finset.sum_sub_distrib, hsubset mask, sub_self]
  have hsingle :
        (∑ submask ∈ mask.powerset,
          (first submask - second submask)) =
          first mask - second mask := by
      apply Finset.sum_eq_single_of_mem mask
        (Finset.mem_powerset_self mask)
      intro submask hsubmask hne
      have hssub : submask ⊂ mask :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.mem_powerset.mp hsubmask, hne⟩
      rw [ih submask hssub]
      simp
  rw [hsingle] at hdiff
  exact sub_eq_zero.mp hdiff

end SymPlGH.Algorithm.Pfaffian.Gaussian
