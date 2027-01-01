module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeStateMarkerFibers
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic
public import Batteries.Data.List.Count
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym

/-!
# Distinct integer nodes for the three-state marker grid

The rectangular candidate order is the standard product-index order.
It may contain zero fiber coefficients but contains no duplicate node.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

/-- Signed-integer candidate node at a physical product-grid index. -/
def threeStateMarkerGridNode (n : ℕ)
    (index : Fin ((n + 1) * (n + 1))) : ℤ :=
  (threeStateMarkerHistogramNode
    (finProdFinEquiv.symm index) : ℤ)

/-- The complete candidate row used by the moment recovery machine. -/
def threeStateMarkerGridNodes (n : ℕ) : List ℤ :=
  List.ofFn (threeStateMarkerGridNode n)

/-- There are `(n + 1) * (n + 1)` grid nodes. -/
@[simp] theorem threeStateMarkerGridNodes_length (n : ℕ) :
    (threeStateMarkerGridNodes n).length =
      (n + 1) * (n + 1) := by
  simp [threeStateMarkerGridNodes]
  ring

end SymPlGH.Problem.GraphMatrix
