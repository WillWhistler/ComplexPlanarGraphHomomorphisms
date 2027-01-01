module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixFullSupportTwoStatePoint
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterResponseSize
public import SymPlGH.Complexity.SizeRelation
public import Mathlib.Tactic

/-!
# Source-paid answer size at the full-support two-state point

Every interaction entry is at most two. Repeating `m` source edge
occurrences at most `m` times therefore gives a natural answer with
polynomial bit length. The complete ordered sample row has a cubic
bound in the checked public graph word.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity

/-- Taking `k` parallel copies of each edge gives `k` times as many edges. -/
@[simp] theorem parallelEdgeCopies_length {n : ℕ}
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    (parallelEdgeCopies edges k).length = edges.length * k := by
  induction edges with
  | nil => simp [parallelEdgeCopies]
  | cons edge rest ih =>
      simp [parallelEdgeCopies, Nat.add_mul, Nat.add_comm]

/-- Exact source-indexed natural answer row for parallel-edge
samples `k=0,...,m`. -/
noncomputable def fullSupportParallelEdgeAnswerRow
    (source : Code) : List ℕ :=
  List.ofFn fun index : Fin ((edgesOfCode source).length + 1) =>
    value fullSupportTwoStateMatrix
      (fullSupportParallelEdgeCode source index.val)

/-- The answer row has one entry more than the number of edges. -/
@[simp] theorem fullSupportParallelEdgeAnswerRow_length
    (source : Code) :
    (fullSupportParallelEdgeAnswerRow source).length =
      (edgesOfCode source).length + 1 := by
  simp [fullSupportParallelEdgeAnswerRow]

end SymPlGH.Problem.GraphMatrix
