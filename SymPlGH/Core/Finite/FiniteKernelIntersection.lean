module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Noetherian.Basic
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
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.GroupWithZero.Submonoid.Primal
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Submodule.IterateMapComap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.GeomSum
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
public import Mathlib.LinearAlgebra.LinearIndependent.Algebra
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.Finiteness.Lattice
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
# Finite intersections of kernels with torsion-free target

In a finite integral module the kernel rank can be minimized over
finite selections. Inserting one more test cannot decrease the rank.
The extra map on the chosen kernel thus has rank zero and vanishes
because its target is torsion-free.
-/

@[expose] public section

namespace SymPlGH

open Module

/-- The common kernel of a family of maps is cut out by finitely many of them. -/
theorem exists_finset_commonKernel {I E V : Type*}
    [AddCommGroup E] [Module.Finite ℤ E] [AddCommGroup V] [HasUniqueDiv V]
    (f : I → E →ₗ[ℤ] V) :
    ∃ S : Finset I, ∀ x : E, (∀ i ∈ S, f i x = 0) ↔ (∀ i, f i x = 0) := by
  classical
  let kernels (S : Finset I) : Submodule ℤ E := ⨅ i ∈ S, LinearMap.ker (f i)
  have read (S : Finset I) (x : E) : x ∈ kernels S ↔ ∀ i ∈ S, f i x = 0 := by
    simp only [kernels, Submodule.mem_iInf, LinearMap.mem_ker]
  let attains (n : ℕ) := ∃ S : Finset I, finrank ℤ (kernels S) = n
  have existsRank : ∃ n, attains n := ⟨finrank ℤ (kernels ∅), ∅, rfl⟩
  obtain ⟨S, minRank⟩ := Nat.find_spec existsRank
  refine ⟨S, fun x => ⟨fun hx a => ?_, fun h i _ => h i⟩⟩
  let add := insert a S
  have sub : kernels add ≤ kernels S := by
    intro y hy
    exact (read S y).mpr fun i hi => (read add y).mp hy i (Finset.mem_insert_of_mem hi)
  have rankEq : finrank ℤ (kernels add) = finrank ℤ (kernels S) :=
    le_antisymm (Submodule.finrank_mono sub)
      (minRank ▸ Nat.find_min' existsRank ⟨add, rfl⟩)
  let extra := (f a).comp (kernels S).subtype
  have kerEq : LinearMap.ker extra = (kernels add).comap (kernels S).subtype := by
    ext y
    change f a y.val = 0 ↔ y.val ∈ kernels add
    rw [read]
    constructor
    · intro h i hi
      rcases Finset.mem_insert.mp hi with rfl | keep
      · exact h
      · exact (read S y.val).mp y.property i keep
    · intro h
      exact h a (Finset.mem_insert_self a S)
  have smallerRank : finrank ℤ (LinearMap.ker extra) = finrank ℤ (kernels S) := by
    rw [kerEq, (Submodule.comapSubtypeEquivOfLe sub).finrank_eq, rankEq]
  have dimensions := (LinearMap.ker extra).finrank_quotient_add_finrank
  rw [extra.quotKerEquivRange.finrank_eq, smallerRank] at dimensions
  have zeroRank : finrank ℤ (LinearMap.range extra) = 0 := by omega
  let _ : Subsingleton (LinearMap.range extra) := Module.finrank_zero_iff.mp zeroRank
  let xx : kernels S := ⟨x, (read S x).mpr hx⟩
  let result : LinearMap.range extra := ⟨extra xx, ⟨xx, rfl⟩⟩
  exact congrArg Subtype.val (Subsingleton.elim result 0)

end SymPlGH
