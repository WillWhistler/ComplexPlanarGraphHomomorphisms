module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixNormalize
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Data.Fintype.Order
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.DSimpPercent

/-!
# The graph polynomial of a natural exponent table

An exponent on each matrix entry defines a polynomial graph value.
Evaluation at a natural base gives the corresponding power matrix.
The constant coefficient counts assignments using only zero-exponent
entries. These identities hold for loops, repeated edges, isolated
vertices and empty graphs.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

/-- The largest fixed entry exponent. It is zero for an empty state
set. -/
def exponentTableMax {d : ℕ}
    (E : Matrix (Fin d) (Fin d) ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d × Fin d)).sup
    (fun pair => E pair.1 pair.2)

end SymPlGH.Problem.GraphMatrix
