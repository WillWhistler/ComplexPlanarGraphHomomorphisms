module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixFullSupportTwoStatePoint
public import SymPlGH.Problem.GraphMatrix.GraphMatrixComponents
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Degree-weighted private leaves for two-state graph matrices

The parent row has two entries per original edge occurrence, in edge
order and then endpoint order. A loop therefore contributes its vertex
twice. Each parent occurrence receives `t` distinct leaves, in parent
then copy order. The original edges are copied `k` times before all
leaf edges.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- The ordered two endpoint occurrences of every source edge. -/
def twoStateHalfEdgeParents {n : ℕ}
    (edges : List (Fin n × Fin n)) : List (Fin n) :=
  edges.flatMap fun edge => [edge.1, edge.2]

/-- There are two half-edges per edge. -/
@[simp] theorem twoStateHalfEdgeParents_length {n : ℕ}
    (edges : List (Fin n × Fin n)) :
    (twoStateHalfEdgeParents edges).length = 2 * edges.length := by
  induction edges with
  | nil => simp [twoStateHalfEdgeParents]
  | cons edge rest ih =>
      simp [twoStateHalfEdgeParents, Nat.mul_add]
      omega

/-- Fresh leaf parents, with `t` copies per endpoint occurrence. -/
def twoStateDegreeLeafParents {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ) : List (Fin n) :=
  (twoStateHalfEdgeParents edges).flatMap fun vertex =>
    List.replicate t vertex

/-- There are `2 * edges.length * t` degree leaf parents. -/
@[simp] theorem twoStateDegreeLeafParents_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (t : ℕ) :
    (twoStateDegreeLeafParents edges t).length =
      2 * edges.length * t := by
  induction edges with
  | nil => simp [twoStateDegreeLeafParents,
      twoStateHalfEdgeParents]
  | cons edge rest ih =>
      simp [twoStateDegreeLeafParents,
        twoStateHalfEdgeParents,
        Nat.mul_add, Nat.add_mul]
      ring

/-- The old graph's `k`-fold edge block, followed by one edge to each
distinct private leaf. -/
def twoStateDegreeLeafEdges {n : ℕ}
    (edges : List (Fin n × Fin n)) (k t : ℕ) :
    List (Fin (n + (twoStateDegreeLeafParents edges t).length) ×
      Fin (n + (twoStateDegreeLeafParents edges t).length)) :=
  ((parallelEdgeCopies edges k).map fun edge =>
    (Fin.castAdd _ edge.1, Fin.castAdd _ edge.2)) ++
  List.ofFn (fun index : Fin (twoStateDegreeLeafParents edges t).length =>
    (Fin.castAdd _ (twoStateDegreeLeafParents edges t)[index],
     Fin.natAdd n index))

/-- The checked source graph with degree-weighted private leaves. -/
def twoStateDegreeLeafCode (source : Code) (k t : ℕ) : Code :=
  let edges := edgesOfCode source
  ofEdges (source.val.variableCount +
      (twoStateDegreeLeafParents edges t).length)
    (twoStateDegreeLeafEdges edges k t)

end SymPlGH.Problem.GraphMatrix
