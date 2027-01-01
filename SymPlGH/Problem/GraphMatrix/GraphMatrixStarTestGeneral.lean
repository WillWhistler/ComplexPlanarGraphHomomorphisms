module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixLoopTestSeparator
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Rooted-star Vandermonde tests on arbitrary finite domains

The `i`th rooted test has an edge from its root to each of the first
`i.val` leaves on a common carrier with `d` leaves. The remaining
leaves are isolated and contribute the constant factor `d`. This
gives a row-scaled Vandermonde matrix on the row sums.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Matrix BigOperators
open SymPlGH.Statement
open SymPlGH.Bridge
open SymPlGH.Reduction.Exact

universe u v

/-- The sum of a row of the matrix. -/
def rowSum {R : Type u} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (a : Fin d) : R :=
  ∑ b : Fin d, M a b

end SymPlGH.Problem.GraphMatrix
