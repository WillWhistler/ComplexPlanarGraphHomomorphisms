module

public import SymPlGH.Core.Finite.FiniteOrderedCupIncidentVertices
public import SymPlGH.Core.Finite.FiniteOrderedCupEulerExact
public import SymPlGH.Core.Finite.FiniteOrderedCupTopCycleRank
/-!
# One-skeleton and triangle components

For an ordered triangle complex in which every edge belongs to a
triangle and the triangles at each vertex form one paired component,
the connected components of the one-skeleton and paired-triangle
components agree after isolated vertices are removed.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]

namespace FiniteOrderedTriangleVertices

variable (K : FiniteOrderedTriangleVertices V E T)

/-- A vertex occurs in one of the three positions of a triangle. -/
def TriangleTouches (vertex : V) (triangle : T) : Prop :=
  vertex = K.vertex0 triangle ∨
    vertex = K.vertex1 triangle ∨
      vertex = K.vertex2 triangle

/-- Incidence conditions that identify vertex and paired-triangle
components of an ordered finite complex. -/
structure ComponentIncidence where
  edgeCover : ∀ edge : E,
    ∃ triangle : T,
      edge = K.edges.edge01 triangle ∨
        edge = K.edges.edge12 triangle ∨
          edge = K.edges.edge02 triangle
  vertexCover : ∀ vertex : V,
    ∃ triangle : T, K.TriangleTouches vertex triangle
  fanConnected : ∀ vertex : V, ∀ first second : T,
    K.TriangleTouches vertex first →
      K.TriangleTouches vertex second →
        Relation.EqvGen K.edges.PairedTriangleStep first second

namespace ComponentIncidence

variable {K}
variable (H : K.ComponentIncidence)

end ComponentIncidence

end FiniteOrderedTriangleVertices

end SymPlGH.Core
