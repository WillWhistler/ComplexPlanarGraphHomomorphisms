module

public import SymPlGH.Core.Finite.FiniteOrderedCupConstraintRank
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A rank-one criterion for finite top cycles

An edge incident to exactly two triangles propagates the coefficient
ratio of any two-cycle relative to a fixed nonzero two-cycle. If these
paired-triangle steps connect all triangles, the two-cycle space is
one-dimensional. Signs and repeated endpoint vertices do not enter
the argument.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {E T : Type*} [Fintype E] [Fintype T]

namespace FiniteOrderedTriangleEdges

variable (K : FiniteOrderedTriangleEdges E T)

/-- Two distinct triangles are paired along an edge carrying no other
triangle boundary coefficient. The two displayed coefficients are
required to be nonzero. -/
def PairedTriangleStep (first second : T) : Prop :=
  first ≠ second ∧
    ∃ edge : E,
      K.twoBoundaryCoefficient edge first ≠ 0 ∧
      K.twoBoundaryCoefficient edge second ≠ 0 ∧
      ∀ other : T, other ≠ first → other ≠ second →
        K.twoBoundaryCoefficient edge other = 0

end FiniteOrderedTriangleEdges

end SymPlGH.Core
