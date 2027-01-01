module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafEquation
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubSemantics
public import SymPlGH.Problem.GraphMatrix.GraphMatrixFullSupportTwoStateResponseSize
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridScheduleProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateDegreeLeafQueryRowProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateHubQueryRowProgram
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic

/-!
# Source-paid response sizes for positive two-state query graphs

The fixed matrix entries bound each natural oracle answer. A checked
source with `m` edge occurrences schedules `k ≤ m` edge copies and
`t ≤ 2m` leaf or hub-spoke copies. The resulting answer has quadratic
bit length in the public source word. The bounds count loops and
repeated source edges as separate occurrences.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- The degree leaf graph has `k` copies of each edge and `t` leaves per half-edge. -/
@[simp] theorem twoStateDegreeLeafEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (k t : ℕ) :
    (twoStateDegreeLeafEdges edges k t).length =
      edges.length * k + 2 * edges.length * t := by
  simp [twoStateDegreeLeafEdges, parallelEdgeCopies_length]

/-- The hub graph has `k + 2 * t` edges per source edge. -/
@[simp] theorem twoStateHubEdges_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (k t : ℕ) :
    (twoStateHubEdges edges k t).length =
      edges.length * (k + 2 * t) := by
  induction edges with
  | nil => simp [twoStateHubEdges]
  | cons edge rest ih =>
      simp [twoStateHubEdges] at *
      nlinarith

/-- The degree leaf code adds two leaf tips per edge to the source vertices. -/
@[simp] theorem twoStateDegreeLeafCode_vertexCount
    (source : Code) (k t : ℕ) :
    (twoStateDegreeLeafCode source k t).val.variableCount =
      source.val.variableCount +
        2 * (edgesOfCode source).length * t := by
  simp [twoStateDegreeLeafCode, ofEdges,
    edgesOfCode_length]

/-- The degree leaf code has `k` constraints per source edge and `2 * t` leaf constraints per
    source edge. -/
@[simp] theorem twoStateDegreeLeafCode_edgeCount
    (source : Code) (k t : ℕ) :
    (twoStateDegreeLeafCode source k t).val.constraints.length =
      (edgesOfCode source).length * k +
        2 * (edgesOfCode source).length * t := by
  simp [twoStateDegreeLeafCode, ofEdges,
    edgesOfCode_length]

/-- The hub code adds one vertex to the source. -/
@[simp] theorem twoStateHubCode_vertexCount
    (source : Code) (k t : ℕ) :
    (twoStateHubCode source k t).val.variableCount =
      source.val.variableCount + 1 := rfl

/-- The hub code has `k + 2 * t` constraints per source edge. -/
@[simp] theorem twoStateHubCode_edgeCount
    (source : Code) (k t : ℕ) :
    (twoStateHubCode source k t).val.constraints.length =
      (edgesOfCode source).length * (k + 2 * t) := by
  simp [twoStateHubCode, ofEdges, edgesOfCode_length]

/-- Flatten the complete outer-major grid of exact natural answers. -/
noncomputable def twoStateGridAnswerRow
    (f : Code → ℕ → ℕ → ℕ) (source : Code) : List ℕ :=
  (List.range ((edgesOfCode source).length + 1)).flatMap fun k =>
    (List.range (2 * (edgesOfCode source).length + 1)).map fun t =>
      f source k t

/-- The grid answer row has one entry per grid cell. -/
@[simp] theorem twoStateGridAnswerRow_length
    (f : Code → ℕ → ℕ → ℕ) (source : Code) :
    (twoStateGridAnswerRow f source).length =
      ((edgesOfCode source).length + 1) *
        (2 * (edgesOfCode source).length + 1) := by
  simp [twoStateGridAnswerRow, List.length_flatMap]

end SymPlGH.Problem.GraphMatrix
