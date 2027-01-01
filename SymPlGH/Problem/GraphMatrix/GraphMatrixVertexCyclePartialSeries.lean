module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixExponentLeafUnpinnedWeightedFiniteQuery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixSeriesSquareSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCyclePathCode
/-!
# Physical path writer as a partial subdivision

Before its private centers are added, the path graph has old ports
and junctions. Every parallel path copy is a selected base edge;
old spokes are plain base edges. The physical graph is the partial
series subdivision of these two lists.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- Port and junction vertex count before private centers are added. -/
def cyclePathBaseVertexCount {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ) : ℕ :=
  cyclePortCount edges + cyclePortCount edges * steps

/-- Old port in the base vertex block. -/
def cyclePathBaseOldPort {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (port : Fin (cyclePortCount edges)) :
    Fin (cyclePathBaseVertexCount edges steps) :=
  Fin.castAdd (cyclePortCount edges * steps) port

/-- Path junction in the base vertex block. -/
def cyclePathBaseJunction {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (junction : Fin steps) :
    Fin (cyclePathBaseVertexCount edges steps) :=
  Fin.natAdd (cyclePortCount edges)
    (finProdFinEquiv (cycle, junction))

/-- First base endpoint of one path block. -/
def cyclePathBaseStart {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (step : Fin (steps + 1)) :
    Fin (cyclePathBaseVertexCount edges steps) :=
  if hzero : step.val = 0 then
    cyclePathBaseOldPort edges steps
      (vertexCycleEdgeAt edges cycle).1
  else
    cyclePathBaseJunction edges steps cycle
      ⟨step.val - 1, by omega⟩

/-- Second base endpoint of one path block. -/
def cyclePathBaseEnd {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (step : Fin (steps + 1)) :
    Fin (cyclePathBaseVertexCount edges steps) :=
  if hlast : step.val = steps then
    cyclePathBaseOldPort edges steps
      (vertexCycleEdgeAt edges cycle).2
  else
    cyclePathBaseJunction edges steps cycle
      ⟨step.val, by omega⟩

/-- One base edge per private center, before subdivision. -/
def cyclePathSelectedBaseEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) :
    List (Fin (cyclePathBaseVertexCount edges steps) ×
      Fin (cyclePathBaseVertexCount edges steps)) :=
  List.ofFn fun index : Fin
      (cyclePathCenterCount edges steps copies) =>
    let edgeStep := cyclePathEdgeStep edges steps copies index
    (cyclePathBaseStart edges steps edgeStep.1 edgeStep.2,
     cyclePathBaseEnd edges steps edgeStep.1 edgeStep.2)

/-- There is one selected base edge per centre. -/
@[simp] theorem cyclePathSelectedBaseEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (steps copies : ℕ) :
    (cyclePathSelectedBaseEdges edges steps copies).length =
      cyclePathCenterCount edges steps copies := by
  simp [cyclePathSelectedBaseEdges]

end SymPlGH.Problem.GraphMatrix
