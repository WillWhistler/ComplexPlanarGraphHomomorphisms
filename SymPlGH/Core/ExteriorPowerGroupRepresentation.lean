module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Subgroup.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Group.TypeTags.Pointwise
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Hom.TypeTags
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.GroupTheory.DedekindFinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Logic.Equiv.Functor
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Exterior powers of finite-dimensional group representations

The functorial exterior-power map sends linear equivalences to
linear equivalences and group representations to representations.
This is the representation interface needed for a Plücker-line
construction from a finite-dimensional subspace stabilizer.
-/

@[expose] public section

namespace SymPlGH

variable {K G V : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V]

/-- Exterior power of a linear equivalence. -/
noncomputable def exteriorPowerLinearEquiv
    (degree : ℕ) (equiv : V ≃ₗ[K] V) :
    (⋀[K]^degree V) ≃ₗ[K] (⋀[K]^degree V) where
  toFun := exteriorPower.map degree equiv.toLinearMap
  invFun := exteriorPower.map degree equiv.symm.toLinearMap
  left_inv := by
    intro vector
    have hcomp : equiv.symm.toLinearMap.comp equiv.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    have hmap := exteriorPower.map_comp
      (n := degree) equiv.toLinearMap equiv.symm.toLinearMap
    rw [hcomp, exteriorPower.map_id] at hmap
    exact congrFun (congrArg DFunLike.coe hmap.symm) vector
  right_inv := by
    intro vector
    have hcomp : equiv.toLinearMap.comp equiv.symm.toLinearMap =
        LinearMap.id := by
      ext x
      simp
    have hmap := exteriorPower.map_comp
      (n := degree) equiv.symm.toLinearMap equiv.toLinearMap
    rw [hcomp, exteriorPower.map_id] at hmap
    exact congrFun (congrArg DFunLike.coe hmap.symm) vector
  map_add' := (exteriorPower.map degree equiv.toLinearMap).map_add
  map_smul' := (exteriorPower.map degree equiv.toLinearMap).map_smul

/-- Apply the induced exterior equivalence to a decomposable
multivector. -/
theorem exteriorPowerLinearEquiv_apply_ιMulti
    (degree : ℕ) (equiv : V ≃ₗ[K] V)
    (vectors : Fin degree → V) :
    exteriorPowerLinearEquiv degree equiv
        (exteriorPower.ιMulti K degree vectors) =
      exteriorPower.ιMulti K degree
        (equiv ∘ vectors) := by
  exact exteriorPower.map_apply_ιMulti equiv.toLinearMap vectors

/-- The exterior-power representation induced from a linear
representation of `G`. -/
noncomputable def exteriorPowerGroupRepresentation
    (degree : ℕ) (representation : G →* (V ≃ₗ[K] V)) :
    G →* ((⋀[K]^degree V) ≃ₗ[K] (⋀[K]^degree V)) where
  toFun g := exteriorPowerLinearEquiv degree (representation g)
  map_one' := by
    apply LinearEquiv.ext
    intro vector
    change exteriorPower.map degree
      (representation 1).toLinearMap vector = vector
    rw [map_one]
    simp
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro vector
    change exteriorPower.map degree
        (representation (g * h)).toLinearMap vector =
      exteriorPower.map degree (representation g).toLinearMap
        (exteriorPower.map degree
          (representation h).toLinearMap vector)
    rw [map_mul]
    have hcomp : (representation g * representation h).toLinearMap =
        (representation g).toLinearMap.comp
          (representation h).toLinearMap := rfl
    rw [hcomp, exteriorPower.map_comp]
    rfl

end SymPlGH
