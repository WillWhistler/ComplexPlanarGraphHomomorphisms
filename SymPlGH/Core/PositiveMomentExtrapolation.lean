module

public import SymPlGH.Core.Finite.FinitePowerSums

/-!
# Positive moments determine the zero-th moment

The indexed bases may repeat. Their equal-base coefficients are added
before a Vandermonde inversion. Every base is required to be nonzero,
so moments at exponents `1, ..., S.card` recover the sum of the
original coefficients. This is the algebraic interpolation step for
virtual length-zero path gadgets.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical BigOperators Matrix

/-- Coefficients with the same base are aggregated into one fiber. -/
noncomputable def aggregatedPowerCoefficient {K : Type*} [Field K] {m : ℕ}
    (base coeff : Fin m → K) (x : K) : K :=
  ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => base i = x),
    coeff i

/-- A candidate set containing every base can replace the exact image
of the base map. Unused candidates have zero coefficient. -/
theorem indexedPowerSum_eq_aggregated_on
    {K : Type*} [Field K] {m : ℕ}
    (base coeff : Fin m → K) (S : Finset K)
    (hcover : ∀ i, base i ∈ S) (k : ℕ) :
    (∑ i : Fin m, coeff i * base i ^ k) =
      ∑ x ∈ S,
        aggregatedPowerCoefficient base coeff x * x ^ k := by
  classical
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      base i ∈ S := by
    intro i _
    exact hcover i
  have hfiber := Finset.sum_fiberwise_of_maps_to hmaps
    (fun i => coeff i * base i ^ k)
  change (∑ i : Fin m, coeff i * base i ^ k) =
    ∑ x ∈ S,
      aggregatedPowerCoefficient base coeff x * x ^ k
  calc
    _ = ∑ x ∈ S,
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter
              (fun i => base i = x),
            coeff i * base i ^ k := hfiber.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      unfold aggregatedPowerCoefficient
      calc
        (∑ i ∈ (Finset.univ : Finset (Fin m)).filter
              (fun i => base i = x),
            coeff i * base i ^ k) =
          ∑ i ∈ (Finset.univ : Finset (Fin m)).filter
              (fun i => base i = x),
            coeff i * x ^ k := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by rw [Finset.sum_mul]

end SymPlGH
