module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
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
# Exterior read and sewn Gram of a one-root host record

The physical word is acted on site by site. The two exterior
reference factors, collected in a single root type, stay intact
throughout the sewing and the exterior read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix
open scoped BigOperators Classical Kronecker

variable {A B C H R W : Type*}

/-- Apply the same matrix independently in every ordered position
of the physical boundary. -/
def hostWordMatrix (m : ℕ) (M : Matrix A B ℂ) :
    Matrix (Fin m → A) (Fin m → B) ℂ :=
  Matrix.of fun x y => ∏ i : Fin m, M (x i) (y i)

/-- The host word matrix entry at two words is the product of the matrix entries at corresponding
    positions. -/
@[simp]
theorem hostWordMatrix_apply (m : ℕ) (M : Matrix A B ℂ)
    (x : Fin m → A) (y : Fin m → B) :
    hostWordMatrix m M x y = ∏ i, M (x i) (y i) := rfl

variable {I X α U : Type} [Fintype I] [Fintype X] [Fintype α] [Fintype U] [Nonempty U]

end SymPlGH.TwoSorted
