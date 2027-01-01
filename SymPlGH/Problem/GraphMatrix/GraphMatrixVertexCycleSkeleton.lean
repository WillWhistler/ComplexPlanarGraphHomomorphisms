module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCyclePorts
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPrintedAlignment

/-!
# Vertex-cycle graph skeleton

Replace every nonisolated source vertex by a cycle of its incidence
ports. Each old edge becomes a spoke joining its two ports. Degree-one
vertices create a cycle loop; degree-two vertices create a two-cycle.
The graph is an intermediate multigraph for path substitution.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The cycle edge leaving a numbered incidence port. -/
def vertexCycleEdgeAt {n : ℕ}
    (edges : List (Fin n × Fin n))
    (index : Fin (edges.length * 2)) :
    Fin (edges.length * 2) × Fin (edges.length * 2) :=
  (index,
    finProdFinEquiv
      (nextEdgePort edges (finProdFinEquiv.symm index)))

/-- One directed cycle occurrence per incidence port. The ordered
pair records an undirected edge occurrence in the graph code. -/
def vertexCycleEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (edges.length * 2) × Fin (edges.length * 2)) :=
  List.ofFn (vertexCycleEdgeAt edges)

/-- There are two cycle edges per source edge. -/
@[simp] theorem vertexCycleEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (vertexCycleEdges edges).length = edges.length * 2 := by
  simp [vertexCycleEdges]

/-- The two ports of each old edge remain joined by one spoke. -/
def vertexCycleSpokes {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    List (Fin (edges.length * 2) × Fin (edges.length * 2)) :=
  List.ofFn fun index : Fin edges.length =>
    (finProdFinEquiv (index, (0 : Fin 2)),
     finProdFinEquiv (index, (1 : Fin 2)))

/-- There is one spoke per source edge. -/
@[simp] theorem vertexCycleSpokes_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (vertexCycleSpokes edges).length = edges.length := by
  simp [vertexCycleSpokes]

/-- Checked public graph for the first vertex-cycle replacement
step. Declared isolated source vertices do not appear in this graph. -/
def vertexCycleSkeletonCode (source : Code) : Code :=
  let edges := edgesOfCode source
  ofEdges (edges.length * 2)
    (vertexCycleEdges edges ++ vertexCycleSpokes edges)

/-- The edges of the skeleton code are the cycle edges followed by the spokes. -/
@[simp] theorem vertexCycleSkeletonCode_edges
    (source : Code) :
    edgesOfCode (vertexCycleSkeletonCode source) =
      vertexCycleEdges (edgesOfCode source) ++
        vertexCycleSpokes (edgesOfCode source) := by
  exact edgesOfCode_ofEdges _

/-- The skeleton code has two vertices per source edge. -/
@[simp] theorem vertexCycleSkeletonCode_vertexCount
    (source : Code) :
    (vertexCycleSkeletonCode source).val.variableCount =
      (edgesOfCode source).length * 2 := by
  rfl

/-- The skeleton code has three constraints per source edge. -/
@[simp] theorem vertexCycleSkeletonCode_edgeCount
    (source : Code) :
    (vertexCycleSkeletonCode source).val.constraints.length =
      3 * (edgesOfCode source).length := by
  simp [vertexCycleSkeletonCode, ofEdges, List.length_append]
  omega

end SymPlGH.Problem.GraphMatrix
