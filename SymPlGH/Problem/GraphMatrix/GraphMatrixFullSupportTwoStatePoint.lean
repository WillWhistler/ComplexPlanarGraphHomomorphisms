module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenters
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The full-support two-state matrix `[[1,1],[1,2]]`

For an ordered graph edge list, repeat each edge `k` times. The value
of the fixed matrix is the evaluation at `2^k` of a polynomial whose
constant coefficient is the ordinary independent-set count. The
identities include loops, repeated edges, isolated vertices, and the
empty graph.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- A fixed full-support natural matrix with determinant one. -/
def fullSupportTwoStateMatrix (first second : Fin 2) : ℕ :=
  if first = 1 ∧ second = 1 then 2 else 1

/-- Ordered edge occurrences repeated in edge-major, copy-minor order. -/
def parallelEdgeCopies {n : ℕ}
    (edges : List (Fin n × Fin n)) (k : ℕ) :
    List (Fin n × Fin n) :=
  edges.flatMap fun edge => List.replicate k edge

/-- A checked public graph retaining all declared vertices. -/
def fullSupportParallelEdgeCode (source : Code) (k : ℕ) : Code :=
  ofEdges source.val.variableCount
    (parallelEdgeCopies (edgesOfCode source) k)

end SymPlGH.Problem.GraphMatrix
