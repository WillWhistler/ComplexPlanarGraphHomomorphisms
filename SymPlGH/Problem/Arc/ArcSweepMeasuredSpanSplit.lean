module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval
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
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.SuccPred.LinearLocallyFinite
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology
/-!
# The exact component spans after an interior cut pair

A measured open piece is the original parameter interval of
one connected component. Deleting the central interval
changes only the two new pieces, with literal endpoint names.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- A nonempty open interval reads one connected component
of the interior parameters of the original edge. -/
def IsMeasuredComponentSpan (A : Set I) (a b : I) : Prop :=
  ∃ x ∈ Ioo a b, connectedComponentIn A x = Ioo a b

/-- The left end of a measured component span is less than its right end. -/
theorem IsMeasuredComponentSpan.left_lt_right {A : Set I} {a b : I}
    (span : IsMeasuredComponentSpan A a b) : a < b := by
  obtain ⟨x,inner,_⟩ := span
  exact inner.1.trans inner.2

/-- The open interval of a measured component span lies in the component. -/
theorem IsMeasuredComponentSpan.subset {A : Set I} {a b : I}
    (span : IsMeasuredComponentSpan A a b) : Ioo a b ⊆ A := by
  obtain ⟨x,_,same⟩ := span
  exact same ▸ connectedComponentIn_subset A x

end PlanarHom.MultiGraph
