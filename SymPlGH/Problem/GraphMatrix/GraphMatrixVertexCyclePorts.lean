module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Data.List.Cycle

/-!
# Incidence ports for vertex-cycle replacement

Every ordered edge occurrence has two distinct incidence ports, even
when the edge is a loop. Ports are numbered by `finProdFinEquiv` and
grouped by their source vertex. The cyclic successor on each group
supplies the cycle edges in the vertex-replacement graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The two incidence slots of every edge occurrence. -/
abbrev EdgePort {n : ℕ}
    (edges : List (Fin n × Fin n)) := Fin edges.length × Fin 2

/-- The source vertex incident to one edge port. The two slots of a
loop remain distinct ports of the same vertex. -/
def edgePortVertex {n : ℕ}
    (edges : List (Fin n × Fin n))
    (port : EdgePort edges) : Fin n :=
  if port.2 = 0 then edges[port.1].1 else edges[port.1].2

/-- All incidence ports in their public numeric order. -/
def allEdgePorts {n : ℕ}
    (edges : List (Fin n × Fin n)) : List (EdgePort edges) :=
  List.ofFn fun index : Fin (edges.length * 2) =>
    finProdFinEquiv.symm index

/-- There are two ports per edge. -/
@[simp] theorem allEdgePorts_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (allEdgePorts edges).length = edges.length * 2 := by
  simp [allEdgePorts]

/-- Every edge port lies in the list of all edge ports. -/
theorem edgePort_mem_allEdgePorts {n : ℕ}
    (edges : List (Fin n × Fin n))
    (port : EdgePort edges) :
    port ∈ allEdgePorts edges := by
  rw [allEdgePorts, List.mem_ofFn']
  exact ⟨finProdFinEquiv port, by simp⟩

/-- The ordered incidence ports at a specified source vertex. -/
def incidentEdgePorts {n : ℕ}
    (edges : List (Fin n × Fin n))
    (vertex : Fin n) : List (EdgePort edges) :=
  (allEdgePorts edges).filter
    (fun port => edgePortVertex edges port = vertex)

/-- An edge port lies among the incident ports of its vertex. -/
theorem edgePort_mem_incidentEdgePorts {n : ℕ}
    (edges : List (Fin n × Fin n))
    (port : EdgePort edges) :
    port ∈ incidentEdgePorts edges (edgePortVertex edges port) := by
  exact List.mem_filter.mpr
    ⟨edgePort_mem_allEdgePorts edges port, by simp⟩

/-- Successor of a port in the cyclic order at its source vertex. -/
def nextEdgePort {n : ℕ}
    (edges : List (Fin n × Fin n))
    (port : EdgePort edges) : EdgePort edges :=
  (incidentEdgePorts edges (edgePortVertex edges port)).next
    port (edgePort_mem_incidentEdgePorts edges port)

end SymPlGH.Problem.GraphMatrix
