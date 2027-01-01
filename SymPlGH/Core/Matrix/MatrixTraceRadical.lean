module

public import SymPlGH.Core.CyclicTraceRadical
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Control.Applicative
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.ToFun

/-!
# Trace radicals of matrix subalgebras

The ordinary matrix trace restricts to a cyclic trace on every matrix
subalgebra. Its annihilator is therefore a two-sided ideal. For the full
matrix algebra this ideal is zero, by the matrix trace separation theorem
in Mathlib. A proper subalgebra can have a nonzero trace radical.
-/

@[expose] public section

namespace SymPlGH

universe u

variable {K : Type u} [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The ordinary matrix trace restricted to a matrix subalgebra. -/
def matrixSubalgebraTrace
    (S : Subalgebra K (Matrix ι ι K)) : CyclicTrace S K where
  toAddMonoidHom :=
    { toFun := fun x => Matrix.trace x.1
      map_zero' := by simp
      map_add' := by intro x y; simp }
  map_mul_comm := by
    intro x y
    exact Matrix.trace_mul_comm x.1 y.1

/-- The matrix subalgebra modulo its trace-negligible ideal. -/
abbrev MatrixVisibleQuotient
    (S : Subalgebra K (Matrix ι ι K)) :=
  (matrixSubalgebraTrace S).VisibleQuotient

end SymPlGH
