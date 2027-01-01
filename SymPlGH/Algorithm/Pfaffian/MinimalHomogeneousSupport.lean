module

public import Mathlib

/-!
# Minimal support for a homogeneous finite sum

For a finite sum whose monomials all use exactly `degree` labelled
coordinates, a nonzero support that becomes zero after every single
coordinate deletion has exactly `degree` coordinates.  This is the
Euler counting identity behind Pfaffian self-reduction.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open Finset
open scoped Classical

noncomputable section

/-- The sum of the coefficients of the terms contained in the allowed set. -/
def homogeneousSupportSum
    {α K : Type*} [DecidableEq α] [AddCommMonoid K]
    (terms : Finset (Finset α)) (coefficient : Finset α → K)
    (allowed : Finset α) : K :=
  ∑ term ∈ terms, if term ⊆ allowed then coefficient term else 0

private theorem subset_erase_iff_of_subset
    {α : Type*} [DecidableEq α]
    {term allowed : Finset α} (hsubset : term ⊆ allowed)
    {x : α} (hx : x ∈ allowed) :
    term ⊆ allowed.erase x ↔ x ∉ term := by
  constructor
  · intro h hmem
    have := h hmem
    simp at this
  · intro hnot y hy
    simp only [mem_erase]
    exact ⟨by aesop, hsubset hy⟩

private theorem deletion_sum_term
    {α K : Type*} [DecidableEq α] [AddCommMonoid K]
    {term allowed : Finset α} (hsubset : term ⊆ allowed)
    (value : K) :
    (∑ x ∈ allowed,
      if term ⊆ allowed.erase x then value else 0) =
        (allowed \ term).card • value := by
  classical
  have hsum :
      (∑ x ∈ allowed,
        if term ⊆ allowed.erase x then value else 0) =
        ∑ x ∈ allowed, if x ∉ term then value else 0 := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [subset_erase_iff_of_subset hsubset hx]
  rw [hsum]
  rw [← Finset.sum_filter]
  have hfilter : allowed.filter (fun x => x ∉ term) = allowed \ term := by
    ext x
    simp
  rw [hfilter, Finset.sum_const]

/-- Summing the homogeneous support sums over all one-element deletions of `allowed` gives
    `allowed.card - degree` times the sum for `allowed`. -/
theorem homogeneousSupportSum_deletion_identity
    {α K : Type*} [DecidableEq α] [AddCommMonoid K]
    (terms : Finset (Finset α)) (coefficient : Finset α → K)
    (allowed : Finset α) (degree : ℕ)
    (hdegree : ∀ term ∈ terms, term.card = degree) :
    (∑ x ∈ allowed,
      homogeneousSupportSum terms coefficient (allowed.erase x)) =
        (allowed.card - degree) •
          homogeneousSupportSum terms coefficient allowed := by
  classical
  unfold homogeneousSupportSum
  rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro term hterm
  by_cases hsubset : term ⊆ allowed
  · have hcard : (allowed \ term).card = allowed.card - degree := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubset,
        hdegree term hterm]
    simp only [ite_eq_left hsubset]
    rw [deletion_sum_term hsubset, hcard]
  · have hnot : ∀ x ∈ allowed, ¬ term ⊆ allowed.erase x := by
      intro x hx h
      exact hsubset (h.trans (Finset.erase_subset x allowed))
    simp only [ite_eq_right hsubset, smul_zero]
    apply Finset.sum_eq_zero
    intro x hx
    simp [hnot x hx]

/-- If all terms have size `degree`, the homogeneous support sum over `allowed` is nonzero, and
    removing any element of `allowed` makes it zero, then `allowed` has exactly `degree` elements. -/
theorem minimal_nonzero_homogeneous_support_card
    {α K : Type*} [DecidableEq α] [Field K] [CharZero K]
    (terms : Finset (Finset α)) (coefficient : Finset α → K)
    (allowed : Finset α) (degree : ℕ)
    (hdegree : ∀ term ∈ terms, term.card = degree)
    (hnonzero : homogeneousSupportSum terms coefficient allowed ≠ 0)
    (hminimal : ∀ x ∈ allowed,
      homogeneousSupportSum terms coefficient (allowed.erase x) = 0) :
    allowed.card = degree := by
  classical
  have hdegree_le : degree ≤ allowed.card := by
    by_contra h
    have hzero : homogeneousSupportSum terms coefficient allowed = 0 := by
      unfold homogeneousSupportSum
      apply Finset.sum_eq_zero
      intro term hterm
      have hnot : ¬ term ⊆ allowed := by
        intro hsub
        have hcard := Finset.card_le_card hsub
        have hdegree' := hdegree term hterm
        omega
      simp [hnot]
    exact hnonzero hzero
  have hid := homogeneousSupportSum_deletion_identity
    terms coefficient allowed degree hdegree
  rw [Finset.sum_eq_zero (by intro x hx; exact hminimal x hx)] at hid
  have hcast : ((allowed.card - degree : ℕ) : K) = 0 := by
    rw [nsmul_eq_mul] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_right hnonzero
  have hsub : allowed.card - degree = 0 := Nat.cast_eq_zero.mp hcast
  omega

end
end SymPlGH.Algorithm.Pfaffian
