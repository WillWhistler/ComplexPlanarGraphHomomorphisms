module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCycleBaseAssignment
public import SymPlGH.Core.PositiveMomentExtrapolation
public import SymPlGH.Core.Finite.FinitePaletteProductClasses
public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCycleSkeleton
public import Mathlib.Data.List.Cycle
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDegreeWeightAbsorption
/-!
# Canonical graph code on incident vertices

The vertex-cycle writer uses only endpoints of old edges. This module
numbers those active vertices in their original order and preserves
the ordered edge occurrences. The complementary vertices are exactly
the declared isolates whose free colour choices require a scalar
correction.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- An old vertex is active when it occurs in an edge endpoint. -/
def IncidentToEdge {n : ℕ}
    (edges : List (Fin n × Fin n)) (vertex : Fin n) : Prop :=
  ∃ edge ∈ edges, vertex = edge.1 ∨ vertex = edge.2

/-- The finite set of vertices mentioned by the edge list. -/
noncomputable def activeVertices {n : ℕ}
    (edges : List (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IncidentToEdge edges)

/-- A vertex is active exactly when it is incident to an edge. -/
@[simp] theorem mem_activeVertices_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (vertex : Fin n) :
    vertex ∈ activeVertices edges ↔
      IncidentToEdge edges vertex := by
  simp [activeVertices]

/-- The first endpoint of every edge is active. -/
theorem edge_left_active {n : ℕ}
    (edges : List (Fin n × Fin n))
    (edge : Fin n × Fin n) (hmem : edge ∈ edges) :
    edge.1 ∈ activeVertices edges := by
  exact (mem_activeVertices_iff edges edge.1).mpr
    ⟨edge, hmem, Or.inl rfl⟩

/-- The second endpoint of every edge is active. -/
theorem edge_right_active {n : ℕ}
    (edges : List (Fin n × Fin n))
    (edge : Fin n × Fin n) (hmem : edge ∈ edges) :
    edge.2 ∈ activeVertices edges := by
  exact (mem_activeVertices_iff edges edge.2).mpr
    ⟨edge, hmem, Or.inr rfl⟩

/-- The canonical renumbering sends each active old vertex to its
position in the finite set's increasing order. -/
noncomputable def activeVertexNumber {n : ℕ}
    (edges : List (Fin n × Fin n))
    (vertex : Fin n) (hactive : vertex ∈ activeVertices edges) :
    Fin (activeVertices edges).card :=
  (activeVertices edges).equivFin ⟨vertex, hactive⟩

/-- Each old edge occurrence becomes one edge on the active carrier,
with its orientation and occurrence order retained. -/
noncomputable def activeEdgeList {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (activeVertices edges).card ×
      Fin (activeVertices edges).card) :=
  edges.attach.map fun edge =>
    (activeVertexNumber edges edge.1.1
      (edge_left_active edges edge.1 edge.2),
     activeVertexNumber edges edge.1.2
      (edge_right_active edges edge.1 edge.2))

/-- Valid public code after removing the declared isolated vertices. -/
noncomputable def activeVertexCode (source : Code) : Code :=
  ofEdges (activeVertices (edgesOfCode source)).card
    (activeEdgeList (edgesOfCode source))

/-- Renaming to active vertices keeps the number of edges. -/
@[simp] theorem activeEdgeList_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (activeEdgeList edges).length = edges.length := by
  simp [activeEdgeList]

/-- The edges of the active code are the renamed edges. -/
@[simp] theorem activeVertexCode_edges (source : Code) :
    edgesOfCode (activeVertexCode source) =
      activeEdgeList (edgesOfCode source) := by
  exact edgesOfCode_ofEdges _

end SymPlGH.Problem.GraphMatrix
