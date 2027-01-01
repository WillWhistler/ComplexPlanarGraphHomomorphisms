module

public import SymPlGH.Source.Map.MapFiniteCornerJoinPredicateInvariant

/-!
# Boundary face successors under a corner join

A finite boundary walk can be represented on a smaller carrier and
embedded in the full map's darts. A corner join swaps exactly two face
successor outputs. When both targets lie in the embedded boundary,
the induced boundary successor is the corresponding target swap.
This is the transport step for a compact grid-boundary invariant.
-/

@[expose] public section

namespace SymPlGH.Source

open scoped Classical

namespace FixedDartMap

/-- On the fixed numbered carrier, a corner join swaps precisely the
two current rotation targets in the face-step output. -/
theorem join_faceStep
    {n : ℕ} (state : FixedDartMap n)
    (site : Fin n × Fin n) (dart : Fin n) :
    (state.join site).faceStep dart =
      Equiv.swap (state.rotationTarget site.1)
        (state.rotationTarget site.2) (state.faceStep dart) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  rfl

end FixedDartMap
end SymPlGH.Source
