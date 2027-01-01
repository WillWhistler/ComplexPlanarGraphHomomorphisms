module

public import SymPlGH.Problem.TwoSorted.TwoSortedSideGaugeClasses

/-!
# Monomial matrices for quotient-block propagation

The invertible-sector argument propagates
monomial matrices along a connected same-shore support graph. This
module gives the finite matrix class and its multiplicative closure.
The diagonal entries are required to be nonzero, as they are for the
unitary matrices used there.
-/

@[expose] public section

namespace SymPlGH.GHStatement

variable {K : Type*} [Field K] {c : ℕ}

/-- Exactly one nonzero entry in each row and each column, represented
by a permutation and a nonzero row scale. -/
def IsMonomialMatrix (M : Matrix (Fin c) (Fin c) K) : Prop :=
  ∃ permutation : Equiv.Perm (Fin c),
    ∃ scale : Fin c → K,
      (∀ i, scale i ≠ 0) ∧
      ∀ i j, M i j = if j = permutation i then scale i else 0

/-- Products of monomial matrices are monomial. -/
theorem IsMonomialMatrix.mul
    {M N : Matrix (Fin c) (Fin c) K}
    (hM : IsMonomialMatrix M)
    (hN : IsMonomialMatrix N) :
    IsMonomialMatrix (M * N) := by
  obtain ⟨permutationM, scaleM, hscaleM, hentryM⟩ := hM
  obtain ⟨permutationN, scaleN, hscaleN, hentryN⟩ := hN
  refine ⟨permutationM.trans permutationN,
    fun i => scaleM i * scaleN (permutationM i),
    fun i => mul_ne_zero (hscaleM i) (hscaleN _), ?_⟩
  intro i j
  have hsingle :
      (M * N) i j =
        M i (permutationM i) * N (permutationM i) j := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_single (permutationM i)
    · intro k _ hk
      rw [hentryM i k, ite_eq_right hk]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsingle, hentryM, hentryN]
  simp only [Equiv.trans_apply, ite_mul, mul_ite]
  by_cases h : j = permutationN (permutationM i)
  · simp [h]
  · simp [h]

/-- Multiplying an arbitrary matrix on the left by a monomial matrix
permutes and rescales its rows. -/
theorem IsMonomialMatrix.mul_apply
    {M H : Matrix (Fin c) (Fin c) K}
    (hM : IsMonomialMatrix M) :
    ∃ (permutation : Equiv.Perm (Fin c)) (scale : Fin c → K),
      (∀ i, scale i ≠ 0) ∧
      (∀ i j, M i j = if j = permutation i then scale i else 0) ∧
      ∀ i j, (M * H) i j = scale i * H (permutation i) j := by
  obtain ⟨permutation, scale, hscale, hentry⟩ := hM
  refine ⟨permutation, scale, hscale, hentry, ?_⟩
  intro i j
  rw [Matrix.mul_apply]
  have hsingle :
      (∑ k : Fin c, M i k * H k j) =
        M i (permutation i) * H (permutation i) j := by
    apply Finset.sum_eq_single (permutation i)
    · intro k _ hk
      rw [hentry i k, ite_eq_right hk]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  rw [hsingle, hentry]
  simp

end SymPlGH.GHStatement
