module

public import SymPlGH.Algorithm.Pfaffian.MatchingCycleIndexedWalk
public import SymPlGH.Algorithm.Pfaffian.MatchingCycleSign

/-!
# Ordering a spanning alternating cycle

When one alternating factor visits every graph vertex, its ordered
vertex projection is a permutation of `Fin (2*m)`. This permutation
places the two matchings in consecutive and cyclically shifted pair
slots. The construction is a concrete special case of the ordering
needed for a cycle in a larger graph.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {K : Type} {m e : ℕ}
variable (edges : Fin e → Edge K (2 * m))
variable (first second : Finset (Fin e))
variable (hfirst : IsPerfectSelection edges first)
variable (hsecond : IsPerfectSelection edges second)

/-- Traversing an incident non-loop edge gives a valid matching pair. -/
theorem Edge.fits_otherEndpoint
    (edge : Edge K (2 * m)) (vertex : Fin (2 * m))
    (hincident : edge.Incident vertex) :
    edge.Fits vertex (edge.otherEndpoint vertex) := by
  rcases hincident with hsource | htarget
  · left
    exact ⟨hsource, by simp [Edge.otherEndpoint, hsource]⟩
  · right
    have hne : vertex ≠ edge.source := by
      intro hsource
      exact edge.distinct (hsource.symm.trans htarget)
    exact ⟨htarget, by simp [Edge.otherEndpoint, hne]⟩

end
end SymPlGH.Algorithm.Pfaffian
