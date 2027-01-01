module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixDirectedBipartiteFiniteQuery
public import Mathlib.Data.List.FinRange

/-!
# Executable incidence scan for the directed double

The semantic finite-query reduction uses only two graph statistics:
whether a vertex occurs in both endpoint columns, and the number of
vertices in neither. These definitions compute both by scanning the
public ordered edge list and the source-paid finite vertex range.
Their standard-TM2 word implementation is a separate bit-cost step.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- Scan the ordered occurrence list for a source endpoint. -/
def sourceSeen {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Bool :=
  edges.any fun edge => decide (edge.1 = v)

/-- Scan the ordered occurrence list for a target endpoint. -/
def targetSeen {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) : Bool :=
  edges.any fun edge => decide (edge.2 = v)

/-- A vertex is seen as a source exactly when some edge starts at it. -/
theorem sourceSeen_eq_true_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    sourceSeen edges v = true ↔ SourceVertex edges v := by
  simp [sourceSeen, SourceVertex, List.any_eq_true]

/-- A vertex is seen as a target exactly when some edge ends at it. -/
theorem targetSeen_eq_true_iff {n : ℕ}
    (edges : List (Fin n × Fin n)) (v : Fin n) :
    targetSeen edges v = true ↔ TargetVertex edges v := by
  simp [targetSeen, TargetVertex, List.any_eq_true]

end SymPlGH.Problem.GraphMatrix
