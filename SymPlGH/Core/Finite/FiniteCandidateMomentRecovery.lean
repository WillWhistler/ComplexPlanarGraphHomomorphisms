module

public import SymPlGH.Core.Finite.FiniteConjugateMomentGrouping

/-!
# Positive moments over a supplied candidate list

A costed candidate enumerator may print nonzero nodes that no
configuration realizes. It may also omit zero products, since every
positive moment kills them. This module proves the finite-sum and
Vandermonde laws for that physical candidate list, including unused
nodes whose fiber coefficients are zero.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators Matrix

variable {K Ω : Type*} [Field K] [Fintype Ω]

/-- Positive moments regroup over any candidate set containing every
nonzero selected product. Unused candidates have zero fiber weight. -/
theorem positiveMoment_grouped_candidates
    (node : Ω → K) (weight : Ω → K)
    (candidates : Finset K)
    (hcover : ∀ configuration, node configuration ≠ 0 →
      node configuration ∈ candidates)
    (hnonzero : ∀ value ∈ candidates, value ≠ 0)
    (k : ℕ) :
    (∑ configuration : Ω,
      weight configuration * node configuration ^ (k + 1)) =
      ∑ value ∈ candidates,
        momentFiberWeight node weight value * value ^ (k + 1) := by
  classical
  rw [positiveMoment_eq_nonzero_filter]
  let selected : Finset Ω := Finset.univ.filter
    (fun configuration => node configuration ≠ 0)
  have hfiber (value : K) (hvalue : value ∈ candidates) :
      ∑ configuration ∈ selected.filter
          (fun configuration => node configuration = value),
        weight configuration * node configuration ^ (k + 1) =
        momentFiberWeight node weight value * value ^ (k + 1) := by
    have hset : selected.filter
        (fun configuration => node configuration = value) =
          Finset.univ.filter
            (fun configuration => node configuration = value) := by
      ext configuration
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        selected]
      constructor
      · exact And.right
      · intro heq
        exact ⟨heq ▸ hnonzero value hvalue, heq⟩
    rw [hset, momentFiberWeight, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro configuration hconfiguration
    exact congrArg (fun x : K =>
      weight configuration * x ^ (k + 1))
      (Finset.mem_filter.mp hconfiguration).2
  calc
    ∑ configuration ∈ selected,
        weight configuration * node configuration ^ (k + 1) =
      ∑ value ∈ candidates,
        ∑ configuration ∈ selected.filter
            (fun configuration => node configuration = value),
          weight configuration * node configuration ^ (k + 1) := by
            symm
            exact Finset.sum_fiberwise_of_maps_to
              (s := selected) (t := candidates)
              (g := node)
              (fun configuration hconfiguration =>
                hcover configuration
                  (Finset.mem_filter.mp hconfiguration).2)
              (fun configuration =>
                weight configuration *
                  node configuration ^ (k + 1))
    _ = ∑ value ∈ candidates,
          momentFiberWeight node weight value *
            value ^ (k + 1) := by
              apply Finset.sum_congr rfl
              exact hfiber

/-- A distinct nonzero candidate list recovers every grouped
coefficient multiplied by its node from the positive moments.
Candidates not attained by any configuration recover zero. -/
theorem recover_grouped_candidatePositiveMoments
    (node : Ω → K) (weight : Ω → K)
    (candidates : List K)
    (hnodup : candidates.Nodup)
    (hcover : ∀ configuration, node configuration ≠ 0 →
      node configuration ∈ candidates)
    (hnonzero : ∀ value ∈ candidates, value ≠ 0) :
    let indexedNode : Fin candidates.length → K := candidates.get
    ((Matrix.vandermonde indexedNode)ᵀ)⁻¹ *ᵥ
      (fun k : Fin candidates.length =>
        ∑ configuration : Ω,
          weight configuration *
            node configuration ^ (k.val + 1)) =
      fun i => momentFiberWeight node weight (indexedNode i) *
        indexedNode i := by
  classical
  dsimp only
  let coeff : K → K := fun value =>
    momentFiberWeight node weight value * value
  have hmoment (k : Fin candidates.length) :
      (∑ configuration : Ω,
        weight configuration * node configuration ^ (k.val + 1)) =
        ∑ i : Fin candidates.length,
          coeff (candidates.get i) *
            candidates.get i ^ k.val := by
    rw [positiveMoment_grouped_candidates node weight
      candidates.toFinset
      (by
        intro configuration hnonzeroNode
        exact List.mem_toFinset.mpr
          (hcover configuration hnonzeroNode))
      (by
        intro value hvalue
        exact hnonzero value
          (List.mem_toFinset.mp hvalue)) k.val]
    rw [nodupList_sum_toFinset_eq_sum_get candidates hnodup]
    apply Finset.sum_congr rfl
    intro i _
    simp only [coeff, pow_succ]
    ring
  simp only [hmoment]
  exact recover_coefficients_of_nodupListPowerMoments
    candidates hnodup coeff

end SymPlGH.Core
