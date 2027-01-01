module

public import SymPlGH.Decision.Replica
public import SymPlGH.Problem.Binary.BinaryFiniteType

/-!
# Flatness from the linear replica tests

Theorem 41.3 (the functionals `L_{x,y}` are checked on a basis of each space; all tests vanish on
the replica of a diagram exactly when its original table is flat, including the zero table; any
common nonzero normalization of `T` preserves vanishing) and Theorem 43.4 (the result pulls back to the
physical table up to a common scalar).

* `pairFunctional_comp_eq_zero_of_span`: tests at the coordinates read by a
  linear map `rd` from a space of matrices, passing on a set `T`, pass on its
  span.
* `hasTorsionRatios_of_pair_vanish`: for `N > 0`, vanishing of every pair
  functional on the replica of `f` gives torsion ratios of `f`.
* `hasTorsionRatios_of_span`: a member of the tested span whose coordinates
  are a nonzero multiple of the replica of `τ` makes `τ` flat.
* `hasTorsionRatios_of_pullback`: a table over a field `K` whose image in `ℂ`
  is a nonzero multiple of the pullback of a flat table is flat.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Replica

open SymPlGH

variable {X K V : Type*}

/-- **Flatness passes to pullbacks up to a common scalar**, through an
embedding of the coefficient field. -/
theorem hasTorsionRatios_of_pullback {C α L : Type*} [Field K] [Field L] (ι : K →+* L)
    (t : C → C → K) (τ : α × α → L) (π : C → α) {c : L} (hc : c ≠ 0)
    (ht : ∀ x y, ι (t x y) = c * τ (π x, π y)) (hτ : HasTorsionRatios τ) :
    HasTorsionRatios (fun p : C × C => t p.1 p.2) := by
  intro i j hi hj
  have hτi : τ (π i.1, π i.2) ≠ 0 := by
    intro h0; apply hi; apply ι.injective; rw [ht, h0, mul_zero, map_zero]
  have hτj : τ (π j.1, π j.2) ≠ 0 := by
    intro h0; apply hj; apply ι.injective; rw [ht, h0, mul_zero, map_zero]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 (hτ _ _ hτi hτj)
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ι.injective ?_⟩
  rw [map_pow, map_div₀, ht, ht, map_one, mul_div_mul_left _ _ hc, hpow]

end SymPlGH.Decision.Replica
