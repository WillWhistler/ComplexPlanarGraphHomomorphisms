module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixConnectedPositiveDiagonalPower
public import SymPlGH.Problem.GraphMatrix.GraphMatrixInjectiveFieldRealizationBGWitness

/-!
# Exact powers with positive real entries

The graph-matrix oracle uses an exact coefficient field. An injective
real realization lets the positive-power construction be performed in
the real field and then read back as an exact matrix power. The rank
witness is transferred by a nonzero minor, so no order on the exact
field is required.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical

/-- A connected, symmetric exact matrix with positive real diagonal
and rank at least two has a power of two with strictly positive real
entries and exact rank at least two. -/
theorem exists_exact_positive_rank_two_two_power
    {n : ℕ} {K : Type*} [Field K]
    (M : Matrix (Fin n) (Fin n) K)
    (realize : K →+* ℝ) (hinjective : Function.Injective realize)
    (hsymm : ∀ i j, M i j = M j i)
    (hnonneg : ∀ i j, 0 ≤ realize (M i j))
    (hdiag : ∀ i, 0 < realize (M i i))
    (root : Fin n)
    (hconnected : symmetricSupportComponent M root = Set.univ)
    (hrank : 2 ≤ M.rank) :
    ∃ t : ℕ,
      (∀ i j, 0 < realize ((M ^ (2 ^ t)) i j)) ∧
      2 ≤ (M ^ (2 ^ t)).rank := by
  let N : Matrix (Fin n) (Fin n) ℝ := M.map realize
  have hsymmN : ∀ i j, N i j = N j i := by
    intro i j
    simp only [N, Matrix.map_apply, hsymm]
  have hnonnegN : ∀ i j, 0 ≤ N i j := hnonneg
  have hdiagN : ∀ i, 0 < N i i := hdiag
  have hconnectedN : symmetricSupportComponent N root = Set.univ := by
    rw [symmetricSupportComponent_injectiveRealization
      realize hinjective M N (fun _ _ => rfl) root]
    exact hconnected
  have hrankN : 2 ≤ N.rank := by
    obtain ⟨i, r, j, s, hminor⟩ :=
      exists_nonzero_rectangular_minor_of_rank_two M hrank
    apply rank_two_of_nonzero_rectangular_minor N i r j s
    intro hminorN
    apply hminor
    apply hinjective
    simpa only [map_mul, N, Matrix.map_apply] using hminorN
  obtain ⟨t, hpos, hrankPower⟩ :=
    exists_positive_rank_preserving_two_power_of_connected_positive_diagonal
      N hsymmN hnonnegN hdiagN root hconnectedN
  let k := 2 ^ t
  have hentry (i j : Fin n) :
      realize ((M ^ k) i j) = (N ^ k) i j := by
    simpa only [Matrix.map_apply] using
      congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j)
        (Matrix.map_pow M realize k)
  refine ⟨t, ?_, ?_⟩
  · intro i j
    rw [hentry]
    exact hpos i j
  · have hrankNPower : 2 ≤ (N ^ k).rank := by
      rw [hrankPower]
      exact hrankN
    obtain ⟨i, r, j, s, hminor⟩ :=
      exists_nonzero_rectangular_minor_of_rank_two (N ^ k) hrankNPower
    apply rank_two_of_nonzero_rectangular_minor (M ^ k) i r j s
    intro hminorM
    apply hminor
    have hmapped := congrArg realize hminorM
    simpa only [map_mul, hentry] using hmapped

end SymPlGH.Problem.GraphMatrix
