module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerSemantics
public import Mathlib.Tactic

/-!
# Assignment fibers for the three-state marker

The source graph is grouped by its numbers of colour-one and colour-two
vertices. A rectangular grid includes unreachable pairs with zero
fiber value, keeping the candidate schedule uniform.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators Classical

/-- The positive node attached to a rectangular histogram index. -/
def threeStateMarkerHistogramNode {n : ℕ}
    (pair : Fin (n + 1) × Fin (n + 1)) : ℕ :=
  2 ^ pair.1.val * 3 ^ pair.2.val

end SymPlGH.Problem.GraphMatrix
