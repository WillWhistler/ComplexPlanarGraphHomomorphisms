module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Isomorphisms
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Balancing the opening tensorator

The right action contracts the base factor of the second opened
carrier. Its balancing differences generate the whole kernel
because every tensor is congruent to the same contraction with
the unit reinserted in that factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K X Y : Type*} [CommRing S]
  [AddCommGroup K] [Module S K] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]

/-- Contract the first two factors by the right action. -/
def openingTensoratorLinearMap (right : X ⊗[S] K →ₗ[S] X) :
    X ⊗[S] (K ⊗[S] Y) →ₗ[S] X ⊗[S] Y :=
  TensorProduct.map right LinearMap.id ∘ₗ (TensorProduct.assoc S X K Y).symm.toLinearMap

/-- The opening tensorator sends `x ⊗ (a ⊗ y)` to `right (x ⊗ a) ⊗ y`. -/
@[simp] theorem openingTensoratorLinearMap_tmul (right : X ⊗[S] K →ₗ[S] X) (x : X) (a : K) (y : Y) :
    openingTensoratorLinearMap right (x ⊗ₜ[S] (a ⊗ₜ[S] y)) = right (x ⊗ₜ[S] a) ⊗ₜ[S] y := by
  simp [openingTensoratorLinearMap]

/-- Place the unit in the base factor of the second opened carrier. -/
def insertOpeningUnit (unit : K) : X ⊗[S] Y →ₗ[S] X ⊗[S] (K ⊗[S] Y) :=
  TensorProduct.map LinearMap.id ((TensorProduct.mk S K Y) unit)

/-- Inserting the opening unit into `x ⊗ y` gives `x ⊗ (unit ⊗ y)`. -/
@[simp] theorem insertOpeningUnit_tmul (unit : K) (x : X) (y : Y) :
    insertOpeningUnit unit (x ⊗ₜ[S] y) = x ⊗ₜ[S] (unit ⊗ₜ[S] y) := by
  simp [insertOpeningUnit]

end SymPlGH.CopyPartition
