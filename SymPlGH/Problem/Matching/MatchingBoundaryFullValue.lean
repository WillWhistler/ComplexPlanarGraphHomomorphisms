module

public import SymPlGH.Problem.Matching.MatchingBoundarySignature
public import SymPlGH.Algorithm.Pfaffian.MatchingNormalization

/-!
# Full-retention boundary matching value

When every vertex is retained, the boundary matching sum agrees with
the labelled perfect-selection sum in the Pfaffian library. The proof
checks the normalization by passing through its exact theorem.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical
noncomputable section

/-- On all vertices, the boundary matching predicate is the
perfect labelled-edge selection predicate. -/
theorem isPerfectSelectionOn_univ_iff
    {K : Type} {m e : ℕ}
    (edges : Fin e → Edge K (2 * m))
    (selected : Finset (Fin e)) :
    IsPerfectSelectionOn edges Finset.univ selected ↔
      IsPerfectSelection edges selected := by
  constructor
  · intro h vertex
    exact h.2 vertex (Finset.mem_univ vertex)
  · intro h
    refine ⟨?_, ?_⟩
    · intro row hrow
      exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro vertex _
      exact h vertex

/-- The full-boundary weighted matching table uses the same
normalization as the labelled Pfaffian matching expansion. -/
theorem matchingBoundaryValue_univ_eq_normalizedMatchingPartition
    {K : Type} [Field K] [CharZero K] {m e : ℕ}
    (edges : Fin e → Edge K (2 * m)) :
    matchingBoundaryValue edges Finset.univ =
      normalizedMatchingPartition edges := by
  rw [normalizedMatchingPartition_eq_perfectSelections]
  unfold matchingBoundaryValue
  simp_rw [isPerfectSelectionOn_univ_iff]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

end
end SymPlGH.GHStatement
