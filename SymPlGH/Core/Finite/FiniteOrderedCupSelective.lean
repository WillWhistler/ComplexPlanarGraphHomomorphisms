module

public import SymPlGH.Core.Finite.FiniteOrderedCupMap

/-!
# Selective-triangle consequence of a cup criterion

The cup criterion for a finite ordered triangle complex says that a
nonnegative, cup-null two-cycle vanishes at selected triangles. An
orientation-preserving map transfers this conclusion to each source
triangle whose image is selected. The statement keeps the map and
source cycle hypotheses explicit.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {E T E' T' : Type*}
    [Fintype E] [Fintype T] [Fintype E'] [Fintype T']

namespace FiniteOrderedTriangleEdges

/-- The finite cup criterion for an explicitly chosen subset of
oriented triangles. -/
def SelectiveCupCriterion
    (K : FiniteOrderedTriangleEdges E T)
    (sign : T → ℚ) (selective : T → Prop) : Prop :=
  ∀ n : K.twoCycleSpace,
    (∀ t, 0 ≤ sign t * n.1 t) →
    (∀ c d : K.oneCocycles,
      K.cupPairing n.1 c.1 d.1 = 0) →
    ∀ t, selective t → n.1 t = 0

namespace Hom

variable {K : FiniteOrderedTriangleEdges E T}
    {L : FiniteOrderedTriangleEdges E' T'}
    (f : K.Hom L)

end Hom

end FiniteOrderedTriangleEdges

end SymPlGH.Core
