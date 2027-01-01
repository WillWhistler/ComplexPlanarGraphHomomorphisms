module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Complex.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Ring.Torsion
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# The turn of a pair read through the isometries of two pieces (Section 15)

See Section 15.

The turn `T(A) = (Cap A Cup)ᵀ` of a letter reverses products when `Cup Cap = 1` (`Fine.turn_mul`). Read on a pair word
through the isometry `U` of a slot piece and the isometry `U'` of its genuine dual piece,
`T_c(X) = U' (Cap (Uᴴ X U) Cup)ᵀ U'ᴴ`, it reverses the products `A B` whose right factor keeps the range of `U`
(`Fine.conjTurn_mul`). A reader commuting with a matrix whose turn is `X` has a turn commuting with `X`
(`Fine.turn_comm_of_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix

/-- **The turn of a pair read through the isometries of two pieces**: `T_c(X) = U' (Cap (Uᴴ X U) Cup)ᵀ U'ᴴ`. -/
def conjTurn {Y V D : Type} [Fintype Y] [Fintype V] [Fintype D] (U : Matrix Y V ℂ) (U' : Matrix Y D ℂ)
    (Cap : Matrix D V ℂ) (Cup : Matrix V D ℂ) (X : Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  U' * (Cap * (Uᴴ * X * U) * Cup)ᵀ * U'ᴴ

end SymPlGH.Evaluation.Odd.Fine
