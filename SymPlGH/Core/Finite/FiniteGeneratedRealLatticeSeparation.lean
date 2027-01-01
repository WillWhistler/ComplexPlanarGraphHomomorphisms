module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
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
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Group.Graph
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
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
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Support.Finset.Card
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.TypeStar

/-!
# Integer coordinates on finitely generated real lattices

The integral span of finitely many real numbers is a finitely
generated torsion-free module over the integers. A nonzero element
therefore has a nonzero integer coordinate in a finite basis.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical

/-- Every nonzero element of the integral span of finitely many reals
is detected by an integer-valued linear functional. -/
theorem exists_integer_coordinate_separating
    {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (w : Submodule.span ℤ (Set.range x)) (hw : w ≠ 0) :
    ∃ coordinate :
        Submodule.span ℤ (Set.range x) →ₗ[ℤ] ℤ,
      coordinate w ≠ 0 := by
  let L := Submodule.span ℤ (Set.range x)
  letI : Module.Finite ℤ L :=
    Module.Finite.span_of_finite ℤ (Set.finite_range x)
  let ⟨n, basis⟩ : Σ n : ℕ, Module.Basis (Fin n) ℤ L :=
    Module.basisOfFiniteTypeTorsionFree'
  have hrepr : basis.repr w ≠ 0 := by
    intro hzero
    apply hw
    apply basis.repr.injective
    simpa using hzero
  have hcoordinate : ∃ i : Fin n, basis.repr w i ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hrepr
    ext i
    exact hnone i
  obtain ⟨i, hi⟩ := hcoordinate
  exact ⟨basis.coord i, by simpa only [Module.Basis.coord_apply] using hi⟩

end SymPlGH.Core
