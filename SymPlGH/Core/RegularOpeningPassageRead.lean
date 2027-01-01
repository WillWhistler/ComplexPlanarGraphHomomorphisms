module

public import Mathlib.LinearAlgebra.TensorProduct.Associator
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
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.ToFun
public import Mathlib.Tactic.TypeStar

/-!
# Passage through a slot of the regular opening

Read a code wire in the base algebra by its slot map. Naturality
along that map makes passage through a carrier agree with the
right action of the base algebra on that carrier.
-/

@[expose] public section

namespace SymPlGH.CopyPartition

open scoped TensorProduct

variable {S K D Y : Type*} [CommSemiring S]
  [AddCommMonoid K] [Module S K] [AddCommMonoid D] [Module S D]
  [AddCommMonoid Y] [Module S Y]

/-- Right multiplication moves the base element across the
carrier and multiplies in the base algebra. -/
def regularRightTransport (mul : K ⊗[S] K →ₗ[S] K) (pass : K ⊗[S] Y ≃ₗ[S] Y ⊗[S] K) :
    K ⊗[S] (Y ⊗[S] K) →ₗ[S] K ⊗[S] Y :=
  TensorProduct.map mul LinearMap.id ∘ₗ (TensorProduct.assoc S K K Y).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id pass.symm.toLinearMap

end SymPlGH.CopyPartition
