module

public import SymPlGH.Core.Finite.FiniteOrderedCupConstraintRank

/-!
# Maps of finite ordered triangle data

A map sends each oriented edge and triangle to one of the same kind,
preserving the three ordered incidences. Pulling back a one-cocycle
and summing a two-chain over triangle fibres preserve the ordered cup
pairing. This is the finite algebraic part of transporting a cup-null
network chain to a palette pair template.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {E T E' T' : Type*}
    [Fintype E] [Fintype T] [Fintype E'] [Fintype T']

/-- An incidence-preserving map of ordered triangle data. -/
structure FiniteOrderedTriangleEdges.Hom
    (K : FiniteOrderedTriangleEdges E T)
    (L : FiniteOrderedTriangleEdges E' T') where
  edgeMap : E → E'
  triangleMap : T → T'
  edge01_map : ∀ t, edgeMap (K.edge01 t) = L.edge01 (triangleMap t)
  edge12_map : ∀ t, edgeMap (K.edge12 t) = L.edge12 (triangleMap t)
  edge02_map : ∀ t, edgeMap (K.edge02 t) = L.edge02 (triangleMap t)

namespace FiniteOrderedTriangleEdges.Hom

variable {K : FiniteOrderedTriangleEdges E T}
    {L : FiniteOrderedTriangleEdges E' T'}
    (f : K.Hom L)

end FiniteOrderedTriangleEdges.Hom

end SymPlGH.Core
