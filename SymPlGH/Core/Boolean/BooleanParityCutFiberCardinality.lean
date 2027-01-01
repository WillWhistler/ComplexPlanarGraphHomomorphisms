module

public import SymPlGH.Algorithm.Pfaffian.FiniteGraphComponentRank
public import Mathlib.FieldTheory.Finiteness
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
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Cardinality of an arbitrary Boolean endpoint-parity fibre

For a finite labelled multigraph, every nonempty fibre of the
`ZMod 2` endpoint cut map has one independent bit per endpoint
component. This includes loops, repeated edge occurrences, isolated
vertices and an empty vertex set. The target parity can vary by edge;
the all-unequal colouring fibre is only one specialization.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical
open SymPlGH.Algorithm.Pfaffian

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (source target : E → V)

/-- Translation by one known solution identifies an arbitrary cut-map
fibre with its homogeneous kernel. -/
noncomputable def endpointCutFiberEquivKernel
    (rhs : E → ZMod 2) (base : V → ZMod 2)
    (hbase : endpointCutMap source target base = rhs) :
    {colour : V → ZMod 2 //
      endpointCutMap source target colour = rhs} ≃
      LinearMap.ker (endpointCutMap source target) where
  toFun colour := ⟨colour.val - base, by
    change endpointCutMap source target (colour.val - base) = 0
    rw [map_sub, colour.property, hbase]
    ext edge
    exact sub_self _⟩
  invFun difference := ⟨base + difference.val, by
    rw [map_add, hbase, difference.property, add_zero]⟩
  left_inv colour := by
    apply Subtype.ext
    ext vertex
    change base vertex + (colour.val vertex - base vertex) = colour.val vertex
    abel
  right_inv difference := by
    apply Subtype.ext
    ext vertex
    change base vertex + difference.val vertex - base vertex = difference.val vertex
    abel

end SymPlGH.Core
