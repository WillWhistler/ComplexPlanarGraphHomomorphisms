module

public import SymPlGH.Algorithm.Pfaffian.MatchingAlternatingCycleList

/-!
# The two directions of a labelled alternating cycle

The tagged alternating-step permutation has two factors for each
geometric cycle. Reversing the current labelled edge sends a state to
the opposite factor. It preserves the edge label and conjugates the
step permutation to its inverse. Consequently the opposite factors
have exactly the same labelled edge set.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical symmDiff

noncomputable section

variable {K : Type} {m e : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- The labelled edges traversed by a tagged factor. -/
def alternatingFactorEdges
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1}) :
    Finset (Fin e) :=
  cycle.supportFinset.image (fun state =>
    alternatingEdge edges first second hfirst hsecond state.val)

/-- All labels in a factor come from the matching symmetric difference. -/
theorem alternatingFactorEdges_subset_symmDiff
    (cycle : Equiv.Perm
      {state : Fin (2 * m) × Bool //
        DiffersAt edges first second hfirst hsecond state.1}) :
    alternatingFactorEdges edges first second hfirst hsecond cycle ⊆
      first ∆ second := by
  intro row hrow
  obtain ⟨witness, _, rfl⟩ := Finset.mem_image.mp hrow
  exact alternatingEdge_mem_symmDiff edges first second hfirst hsecond
    witness.val witness.property

end
end SymPlGH.Algorithm.Pfaffian
