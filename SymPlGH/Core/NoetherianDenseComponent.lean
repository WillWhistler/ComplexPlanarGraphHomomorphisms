module

public import Mathlib.Topology.NoetherianSpace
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
public import Batteries.Tactic.SeqFocus
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.UpperLower.Fibration
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.InferParam
public import Mathlib.Tactic.IrreducibleDef
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.WithTopology

/-!
# Restricting a dense set to an irreducible component

In a Noetherian space the complement of the other components
is open and dense in the chosen component. A dense input set
meets this open part densely.
-/

@[expose] public section

namespace SymPlGH

/-- In a Noetherian space an irreducible component lies in the closure of its intersection with a
    dense set. -/
theorem irreducibleComponent_subset_closure_inter_dense
    {T : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T]
    (C D : Set T) (component : C ∈ irreducibleComponents T) (dense : Dense D) :
    C ⊆ closure (C ∩ D) := by
  let other := irreducibleComponents T \ {C}
  let O := (⋃₀ other)ᶜ
  have closedOthers : IsClosed (⋃₀ other) := by
    rw [Set.sUnion_eq_biUnion]
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      (fun W hw => isClosed_of_mem_irreducibleComponents W hw.1)
  have openO : IsOpen O := closedOthers.isOpen_compl
  have equal : closure O = C :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents C component
  have subset : O ⊆ C := equal ▸ subset_closure
  have covered : O ⊆ closure (C ∩ D) := by
    intro a ha
    apply closure_mono (Set.inter_subset_inter_left D subset)
    exact openO.inter_closure ⟨ha, dense a⟩
  calc
    C = closure O := equal.symm
    _ ⊆ _ := closure_minimal covered isClosed_closure

end SymPlGH
