module

public import SymPlGH.Algorithm.Pfaffian.MatchingSelectionProperties

/-!
# An odd closed block forces a Pfaffian to vanish

In every perfect pairing of an even index set, an odd subset has a
crossing pair. If a matrix has zero entries across that subset, every
Pfaffian pairing summand vanishes. This handles the odd occupied
vertex-chart blocks in a block-diagonal Gaussian packet.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

private theorem odd_subset_has_crossing_pair
    {m : ℕ} (subset : Finset (Fin (2 * m)))
    (hodd : subset.card % 2 = 1)
    (σ : Equiv.Perm (Fin (2 * m))) :
    ∃ pair : Fin m,
      (σ (blockFirst pair) ∈ subset) ≠
        (σ (blockSecond pair) ∈ subset) := by
  by_contra hnone
  push Not at hnone
  have hcard : (subset.card : ZMod 2) =
      ∑ pair : Fin m,
        ((if σ (blockFirst pair) ∈ subset then 1 else 0) +
         (if σ (blockSecond pair) ∈ subset then 1 else 0)) := by
    calc
      (subset.card : ZMod 2) =
          ∑ x : Fin (2 * m),
            if x ∈ subset then (1 : ZMod 2) else 0 := by
        rw [Finset.sum_boole]
        simp
      _ = ∑ x : Fin (2 * m),
            if σ x ∈ subset then (1 : ZMod 2) else 0 := by
        symm
        apply Fintype.sum_equiv σ
        intro x
        rfl
      _ = ∑ p : Fin m × Fin 2,
            if σ (blockIndexEquiv m p) ∈ subset
            then (1 : ZMod 2) else 0 := by
        symm
        apply Fintype.sum_equiv (blockIndexEquiv m)
        intro p
        rfl
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro pair _
        simp only [Fin.sum_univ_two, blockIndexEquiv_zero,
          blockIndexEquiv_one]
  have hzero : (subset.card : ZMod 2) = 0 := by
    rw [hcard]
    apply Finset.sum_eq_zero
    intro pair _
    have hsame := hnone pair
    by_cases h : σ (blockFirst pair) ∈ subset
    · have h' : σ (blockSecond pair) ∈ subset := by
        simpa [h] using hsame
      simp [h, h']
      decide
    · have h' : σ (blockSecond pair) ∉ subset := by
        simpa [h] using hsame
      simp [h, h']
  have hone : (subset.card : ZMod 2) = 1 := by
    calc
      (subset.card : ZMod 2) =
          ((subset.card % 2 : ℕ) : ZMod 2) :=
        (ZMod.natCast_mod subset.card 2).symm
      _ = 1 := by rw [hodd]; rfl
  exact one_ne_zero (hone.symm.trans hzero)

/-- If an odd subset of the even matrix index set has no nonzero
entries across its boundary, then every perfect-pairing summand
contains a zero factor. No skew hypothesis is needed for this
combinatorial Pfaffian vanishing law. -/
theorem pfaffian_zero_of_odd_closed_subset
    {K : Type} [Field K] {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (subset : Finset (Fin (2 * m)))
    (hodd : subset.card % 2 = 1)
    (hcross : ∀ first second : Fin (2 * m),
      first ∈ subset → second ∉ subset →
        matrix first second = 0 ∧ matrix second first = 0) :
    pfaffian matrix = 0 := by
  have hprod (σ : Equiv.Perm (Fin (2 * m))) :
      ∏ pair : Fin m,
        matrix (σ (blockFirst pair))
          (σ (blockSecond pair)) = 0 := by
    obtain ⟨pair, hdiff⟩ :=
      odd_subset_has_crossing_pair subset hodd σ
    have hentry : matrix (σ (blockFirst pair))
        (σ (blockSecond pair)) = 0 := by
      by_cases hfirst : σ (blockFirst pair) ∈ subset
      · have hsecond : σ (blockSecond pair) ∉ subset := by
          intro hs
          exact hdiff (propext ⟨fun _ => hs, fun _ => hfirst⟩)
        exact (hcross _ _ hfirst hsecond).1
      · have hsecond : σ (blockSecond pair) ∈ subset := by
          by_contra hs
          exact hdiff (propext ⟨fun h => False.elim (hfirst h),
            fun h => False.elim (hs h)⟩)
        exact (hcross _ _ hsecond hfirst).2
    exact Finset.prod_eq_zero (Finset.mem_univ pair) hentry
  rw [pfaffian_eq_block matrix]
  simp [blockSummand, hprod]

/-- The same vanishing law with an explicit even-cardinality witness,
for principal submatrices whose size is an expression rather than a
literal `2 * m`. -/
theorem pfaffian_zero_of_odd_closed_subset_of_card
    {K : Type} [Field K] {n m : ℕ}
    (hcard : n = 2 * m)
    (matrix : Matrix (Fin n) (Fin n) K)
    (subset : Finset (Fin n))
    (hodd : subset.card % 2 = 1)
    (hcross : ∀ first second : Fin n,
      first ∈ subset → second ∉ subset →
        matrix first second = 0 ∧ matrix second first = 0) :
    pfaffian matrix = 0 := by
  subst n
  exact pfaffian_zero_of_odd_closed_subset
    matrix subset hodd hcross

end SymPlGH.Algorithm.Pfaffian
