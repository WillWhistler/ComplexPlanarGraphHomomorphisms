module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixVertexCycleSkeleton
public import Mathlib.Data.List.Cycle
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDegreeWeightAbsorption
public import Mathlib.Tactic

/-!
# Physical vertex-cycle path graph

Each cycle edge of the port graph is replaced by `steps + 1` blocks.
Every block consists of `copies` parallel private length-two paths.
The original spoke edges stay in place. The old ports, internal path
junctions, and private centers occupy disjoint consecutive blocks of
the checked public graph code.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- There is one cycle edge per old incidence port. -/
abbrev cyclePortCount {n : ℕ}
    (edges : List (Fin n × Fin n)) : ℕ := edges.length * 2

/-- Private center count for all path blocks. -/
def cyclePathCenterCount {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) : ℕ :=
  cyclePortCount edges * (steps + 1) * copies

/-- Old ports, internal junctions, then private centers. -/
def cyclePathVertexCount {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) : ℕ :=
  cyclePortCount edges + cyclePortCount edges * steps +
    cyclePathCenterCount edges steps copies

/-- An old incidence port in the first vertex block. -/
def cyclePathOldPort {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (port : Fin (cyclePortCount edges)) :
    Fin (cyclePathVertexCount edges steps copies) :=
  Fin.castAdd (cyclePathCenterCount edges steps copies)
    (Fin.castAdd (cyclePortCount edges * steps) port)

/-- A private junction between consecutive blocks of one cycle
edge. -/
def cyclePathJunction {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (junction : Fin steps) :
    Fin (cyclePathVertexCount edges steps copies) :=
  Fin.castAdd (cyclePathCenterCount edges steps copies)
    (Fin.natAdd (cyclePortCount edges)
      (finProdFinEquiv (cycle, junction)))

/-- A private center from the final vertex block. -/
def cyclePathCenter {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (index : Fin (cyclePathCenterCount edges steps copies)) :
    Fin (cyclePathVertexCount edges steps copies) :=
  Fin.natAdd (cyclePortCount edges + cyclePortCount edges * steps)
    index

/-- First endpoint of the block at a cycle edge and path step. -/
def cyclePathBlockStart {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (step : Fin (steps + 1)) :
    Fin (cyclePathVertexCount edges steps copies) :=
  if hzero : step.val = 0 then
    cyclePathOldPort edges steps copies
      (vertexCycleEdgeAt edges cycle).1
  else
    cyclePathJunction edges steps copies cycle
      ⟨step.val - 1, by omega⟩

/-- Second endpoint of the block at a cycle edge and path step. -/
def cyclePathBlockEnd {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (cycle : Fin (cyclePortCount edges))
    (step : Fin (steps + 1)) :
    Fin (cyclePathVertexCount edges steps copies) :=
  if hlast : step.val = steps then
    cyclePathOldPort edges steps copies
      (vertexCycleEdgeAt edges cycle).2
  else
    cyclePathJunction edges steps copies cycle
      ⟨step.val, by omega⟩

/-- The cycle edge and block attached to a private center. Its index
also includes a parallel-copy coordinate. -/
def cyclePathEdgeStep {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (centerIndex : Fin (cyclePathCenterCount edges steps copies)) :
    Fin (cyclePortCount edges) × Fin (steps + 1) :=
  finProdFinEquiv.symm
    (finProdFinEquiv.symm centerIndex).1

/-- The first or second edge at one private center. -/
def cyclePathBlockEdgeAt {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ)
    (index : Fin (cyclePathCenterCount edges steps copies * 2)) :
    Fin (cyclePathVertexCount edges steps copies) ×
      Fin (cyclePathVertexCount edges steps copies) :=
  let centerSide := finProdFinEquiv.symm index
  let centerIndex := centerSide.1
  let edgeStep := cyclePathEdgeStep edges steps copies centerIndex
  let center := cyclePathCenter edges steps copies centerIndex
  if centerSide.2 = 0 then
    (cyclePathBlockStart edges steps copies
      edgeStep.1 edgeStep.2, center)
  else
    (center, cyclePathBlockEnd edges steps copies
      edgeStep.1 edgeStep.2)

/-- One center per cycle edge, block, and parallel copy, with two
ordered edge occurrences at each center. -/
def cyclePathBlockEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) :
    List (Fin (cyclePathVertexCount edges steps copies) ×
      Fin (cyclePathVertexCount edges steps copies)) :=
  List.ofFn fun index : Fin (cyclePathCenterCount edges steps copies * 2) =>
    cyclePathBlockEdgeAt edges steps copies index

/-- There are two block edges per centre. -/
@[simp] theorem cyclePathBlockEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) :
    (cyclePathBlockEdges edges steps copies).length =
      2 * cyclePathCenterCount edges steps copies := by
  simp [cyclePathBlockEdges, Nat.mul_comm]

/-- Old spokes lifted into the first vertex block. -/
def cyclePathSpokeEdges {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) :
    List (Fin (cyclePathVertexCount edges steps copies) ×
      Fin (cyclePathVertexCount edges steps copies)) :=
  (vertexCycleSpokes edges).map fun edge =>
    (cyclePathOldPort edges steps copies edge.1,
     cyclePathOldPort edges steps copies edge.2)

/-- There is one spoke edge per source edge. -/
@[simp] theorem cyclePathSpokeEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n))
    (steps copies : ℕ) :
    (cyclePathSpokeEdges edges steps copies).length =
      edges.length := by
  simp [cyclePathSpokeEdges]

/-- The public graph for all positive-length path replacements.
`steps = n - 1`, so `steps ≥ 1` gives the safe physical range
`n ≥ 2` for degree-one vertex cycles. -/
def vertexCyclePathCode
    (source : Code) (steps copies : ℕ) : Code :=
  let edges := edgesOfCode source
  ofEdges (cyclePathVertexCount edges steps copies)
    (cyclePathBlockEdges edges steps copies ++
      cyclePathSpokeEdges edges steps copies)

/-- The edges of the cycle path code are the block edges followed by the spoke edges. -/
@[simp] theorem vertexCyclePathCode_edges
    (source : Code) (steps copies : ℕ) :
    edgesOfCode (vertexCyclePathCode source steps copies) =
      cyclePathBlockEdges (edgesOfCode source) steps copies ++
        cyclePathSpokeEdges (edgesOfCode source) steps copies := by
  exact edgesOfCode_ofEdges _

/-- The cycle path code has the cycle path vertex count. -/
@[simp] theorem vertexCyclePathCode_vertexCount
    (source : Code) (steps copies : ℕ) :
    (vertexCyclePathCode source steps copies).val.variableCount =
      cyclePathVertexCount (edgesOfCode source) steps copies := by
  rfl

/-- The cycle path code has two block constraints per centre plus the spokes. -/
@[simp] theorem vertexCyclePathCode_edgeCount
    (source : Code) (steps copies : ℕ) :
    (vertexCyclePathCode source steps copies).val.constraints.length =
      2 * cyclePathCenterCount (edgesOfCode source)
        steps copies + (edgesOfCode source).length := by
  simp [vertexCyclePathCode, ofEdges, List.length_append]

end SymPlGH.Problem.GraphMatrix
