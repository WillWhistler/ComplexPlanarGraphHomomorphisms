module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Complex.Basic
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
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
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
# Matrices applied to basis vectors

A matrix applied to the basis vector at `j` reads its column `j` (`mulVec_single_one_apply`), and a Kronecker product
applied to the basis vector at `(a, b)` is the product of the columns of its two factors (`kron_mulVec_single`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeGenerator

open scoped Matrix Kronecker

/-- A matrix applied to a basis vector is its column. -/
theorem mulVec_single_one_apply {α β : Type*} [Fintype β] [DecidableEq β] (M : Matrix α β ℂ)
    (j : β) (i : α) : (M *ᵥ Pi.single j 1) i = M i j := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A Kronecker product applied to a basis vector at a pair. -/
theorem kron_mulVec_single {A B C D : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix C A ℂ) (N : Matrix D B ℂ) (a : A) (b : B) :
    (M ⊗ₖ N) *ᵥ Pi.single (a, b) 1 = fun p => (M *ᵥ Pi.single a 1) p.1 * (N *ᵥ Pi.single b 1) p.2 := by
  funext ⟨c, d⟩
  rw [mulVec_single_one_apply, mulVec_single_one_apply, mulVec_single_one_apply]
  simp [Matrix.kroneckerMap_apply]

end SymPlGH.Evaluation.Symmetric.CodeGenerator
