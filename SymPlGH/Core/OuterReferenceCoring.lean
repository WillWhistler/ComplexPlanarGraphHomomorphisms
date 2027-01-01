module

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
# The outer reference coring on a supported base

The branch inserts the supported base unit between its two
outside factors. Each child completion first multiplies its
two base inputs. Left linearity at the second child retains
the matrix order when the branch is closed by its section.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker BigOperators

variable {F U : Type*} [Field F] [Fintype U] [DecidableEq U]

local notation "Id" => (1 : Matrix U U F)

/-- A regular right action commutes with multiplication on
the left, in the supplied reference register coordinates. -/
def RegularLeftLinear (product : Matrix U (U × U) F) (A : Matrix U U F) : Prop :=
  product * (Id ⊗ₖ A) = A * product

namespace RegularLeftLinear

variable {product : Matrix U (U × U) F}

/-- The identity is regular left linear. -/
theorem one : RegularLeftLinear product (1 : Matrix U U F) := by
  unfold RegularLeftLinear
  rw [Matrix.one_kronecker_one,Matrix.mul_one,Matrix.one_mul]

/-- Products of regular left linear matrices are regular left linear. -/
theorem mul {A B : Matrix U U F} (first : RegularLeftLinear product A) (second : RegularLeftLinear product B) :
    RegularLeftLinear product (A * B) := by
  change product * (Id ⊗ₖ (A * B)) = (A * B) * product
  have expand : Id ⊗ₖ (A * B) = (Id ⊗ₖ A) * (Id ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [expand,← Matrix.mul_assoc,show product * (Id ⊗ₖ A) = A * product from first,
    Matrix.mul_assoc,show product * (Id ⊗ₖ B) = B * product from second, ← Matrix.mul_assoc]

/-- Scalar multiples of regular left linear matrices are regular left linear. -/
theorem smul {A : Matrix U U F} (h : RegularLeftLinear product A) (s : F) :
    RegularLeftLinear product (s • A) := by
  unfold RegularLeftLinear at *
  rw [Matrix.kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,h]

/-- Finite sums of regular left linear matrices are regular left linear. -/
theorem sum {ι : Type*} [Fintype ι] (A : ι → Matrix U U F)
    (h : ∀ i, RegularLeftLinear product (A i)) : RegularLeftLinear product (∑ i, A i) := by
  unfold RegularLeftLinear at *
  have spread : Id ⊗ₖ (∑ i, A i) = ∑ i, Id ⊗ₖ A i := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]
  rw [spread,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => h i)

end RegularLeftLinear

end SymPlGH.CopyPartition
