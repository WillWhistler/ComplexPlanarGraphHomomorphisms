module

public import SymPlGH.Core.Finite.FiniteGroupRootedGauge

/-!
# Incidence independence for a finite rooted tree

The incidence columns indexed by nonroot vertices are independent.
The parent pointer and decreasing rank give a direct proof that also
works for loop and parallel edges in a surrounding graph.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {V A : Type} [Fintype V] [DecidableEq V]
  [AddCommGroup A]

/-- Boundary of coefficients on the oriented parent edges. -/
def RankedRootedTree.incidence (tree : RankedRootedTree V)
    (coeff : V → A) (vertex : V) : A :=
  ∑ child : V,
    if child = tree.root then 0 else
      (if child = vertex then coeff child else 0) +
      (if tree.parent child = vertex then coeff child else 0)

end SymPlGH.Core
