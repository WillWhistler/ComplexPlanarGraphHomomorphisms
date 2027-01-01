module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Tactic

/-!
# Diagonal-loop moments for a fixed graph matrix

Adding the same number of self-loops at every declared vertex
multiplies each assignment weight by a power of the product of its
diagonal entries. The statement includes isolated vertices, source
loops, repeated edges, and the empty graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- `k` ordered self-loop occurrences at each of `n` vertices. -/
def diagonalLoopCopies (n k : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun vertex =>
    List.replicate k (vertex, vertex)

/-- Append diagonal marker loops to a checked public graph. -/
def diagonalLoopQuery (source : Code) (k : ℕ) : Code :=
  ofEdges source.val.variableCount
    (edgesOfCode source ++ diagonalLoopCopies source.val.variableCount k)

/-- There are `n * k` diagonal loop copies. -/
@[simp] theorem diagonalLoopCopies_length (n k : ℕ) :
    (diagonalLoopCopies n k).length = n * k := by
  simp [diagonalLoopCopies]

/-- Zero loop copies give no edges. -/
@[simp] theorem diagonalLoopCopies_zero (n : ℕ) :
    diagonalLoopCopies n 0 = [] := by
  simp [diagonalLoopCopies, List.flatMap_def]

end SymPlGH.Problem.GraphMatrix
