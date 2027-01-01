module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Operations
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monomial
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar
/-!
# Regrouping the diagonal series-stretch subset formula

The graph-theoretic series rank lemma is separate: when every original
edge is replaced by a path, a selected stretched-edge set has a cycle
only through original edges whose entire path is selected. Once that
lemma supplies the displayed subset formula for the stretched Tutte
polynomial, this file groups its terms into the low-degree rank digits
used by monic polynomial recovery. It does not construct a graph writer
or assert the series rank lemma.
-/

@[expose] public section

namespace SymPlGH.Problem

open Polynomial

variable {E : Type*} [Fintype E]

end SymPlGH.Problem
