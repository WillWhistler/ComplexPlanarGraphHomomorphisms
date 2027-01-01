module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFiberAlgebra
public import SymPlGH.Problem.GraphMatrix.GraphMatrixDiagonalLoopMoments
public import Mathlib.Tactic

/-!
# A three-state diagonal-marker graph matrix

Every added self-loop reads one diagonal entry of the fixed matrix.
The ordered source edges, declared vertices, and repeated occurrences
are retained by the loop query.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical

/-- Each declared source vertex receives `k` ordered loop occurrences. -/
def threeStateMarkerLoops (n k : ℕ) : List (Fin n × Fin n) :=
  diagonalLoopCopies n k

/-- Checked public graph query retaining all original edge occurrences. -/
def threeStateMarkerLoopQuery (source : Code) (k : ℕ) : Code :=
  diagonalLoopQuery source k

/-- There are `k` loops at each vertex. -/
@[simp] theorem threeStateMarkerLoops_length (n k : ℕ) :
    (threeStateMarkerLoops n k).length = n * k := by
  exact diagonalLoopCopies_length n k

end SymPlGH.Problem.GraphMatrix
