module

public import SymPlGH.Core.Finite.FiniteOrderedCupCoboundary

/-!
# Removing isolated vertices from ordered triangle data

The edge and triangle cochain spaces are unchanged when the vertex
type is restricted to endpoints of actual edges. Zero-coboundaries,
and hence exactness of rational one-cocycles, agree under this
restriction.
-/

@[expose] public section

namespace SymPlGH.Core

variable {V E T : Type*} [Fintype E] [Fintype T]

namespace FiniteOrderedTriangleVertices

variable (K : FiniteOrderedTriangleVertices V E T)

/-- A vertex appearing as an endpoint of an actual edge. -/
def IsIncidentVertex (vertex : V) : Prop :=
  ∃ edge : E, K.source edge = vertex ∨ K.target edge = vertex

/-- Vertex type after dropping isolated vertices. -/
abbrev IncidentVertex := {vertex : V // K.IsIncidentVertex vertex}

noncomputable instance [Fintype V] : Fintype K.IncidentVertex := by
  classical
  infer_instance

end FiniteOrderedTriangleVertices

end SymPlGH.Core
