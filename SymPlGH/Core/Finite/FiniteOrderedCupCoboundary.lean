module

public import SymPlGH.Core.Finite.FiniteOrderedCupConstraintRank

/-!
# Coboundary invariance of the ordered cup on two-cycles

The ordered Alexander–Whitney cup changes by a two-coboundary when
either one-cocycle changes by a zero-cochain coboundary. Its pairing
with a two-cycle is therefore unchanged. The finite incidence data
make the triangle identities explicit.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {V E T : Type*} [Fintype E] [Fintype T]

/-- Ordered triangle vertices and consistent oriented edge endpoints. -/
structure FiniteOrderedTriangleVertices (V E T : Type*) where
  edges : FiniteOrderedTriangleEdges E T
  source : E → V
  target : E → V
  vertex0 : T → V
  vertex1 : T → V
  vertex2 : T → V
  edge01_source : ∀ t, source (edges.edge01 t) = vertex0 t
  edge01_target : ∀ t, target (edges.edge01 t) = vertex1 t
  edge12_source : ∀ t, source (edges.edge12 t) = vertex1 t
  edge12_target : ∀ t, target (edges.edge12 t) = vertex2 t
  edge02_source : ∀ t, source (edges.edge02 t) = vertex0 t
  edge02_target : ∀ t, target (edges.edge02 t) = vertex2 t

namespace FiniteOrderedTriangleVertices

variable (K : FiniteOrderedTriangleVertices V E T)

/-- Zero-cochain coboundary on an upward-oriented edge. -/
def zeroCoboundary (g : V → ℚ) (e : E) : ℚ :=
  g (K.target e) - g (K.source e)

end FiniteOrderedTriangleVertices

end SymPlGH.Core
