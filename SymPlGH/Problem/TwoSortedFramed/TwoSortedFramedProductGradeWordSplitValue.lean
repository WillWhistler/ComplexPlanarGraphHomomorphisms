module

public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedProductShiftReverse

/-!
# Equality-path contraction for graded mark-word splitting

A scalar-normalized exact-equality connector contracts a path of
same-shore colour variables to one colour. The result holds inside an
arbitrary global assignment sum and accounts for one scalar per path
edge. It is the value calculation needed by the vertex-splitting step. Printing a planar bipartite graph with actual
connector gadgets and legal vertex grades is a separate construction.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted
open scoped Classical BigOperators

/-- A scalar-normalized equality connector between adjacent pieces. -/
def scaledEqualityConnector {α K : Type*} [DecidableEq α]
    [Zero K] (scalar : K) (x y : α) : K :=
  if x = y then scalar else 0

end SymPlGH.TwoSorted
