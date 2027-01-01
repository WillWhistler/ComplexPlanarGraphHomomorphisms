module

public import SymPlGH.Source.Map.MapFiniteCornerJoinSafeWalk
public import SymPlGH.Source.Map.MapVertexCornerFaceMerge
public import SymPlGH.Source.GeneratedComponentInvariant

/-!
# Invariant cuts through fixed-dart corner joins

A predicate constant on the two corners of each join remains invariant
under rotation and pairing throughout the fold. Opposite sides of
such a cut cannot become connected. The lemma makes no planarity
assumption and applies to predicates induced by initial crossing
intervals.
-/

@[expose] public section

namespace SymPlGH.Source

open scoped Classical

namespace FixedDartMap

/-- The rotation target after a join is the old target composed with the transposition of the two
    site targets. -/
theorem join_rotationTarget {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) (dart : Fin n) :
    (state.join site).rotationTarget dart =
      Equiv.swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) (state.rotationTarget dart) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  rfl

end FixedDartMap
end SymPlGH.Source
