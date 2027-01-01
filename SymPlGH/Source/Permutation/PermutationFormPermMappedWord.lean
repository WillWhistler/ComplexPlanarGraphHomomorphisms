module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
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
public import Mathlib.Algebra.Group.Submonoid.Finite
public import Mathlib.Algebra.GroupWithZero.Indicator
public import Mathlib.Algebra.GroupWithZero.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Closure
public import Mathlib.GroupTheory.Perm.Support.NoncommProd
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# A cyclic word under an injective map on its entries

When a mapped word has no duplicates, its `formPerm` successor at a
mapped entry is the mapped successor in the original word. The map
need only be injective on this word; it may collide elsewhere.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv

/-- The cycle of a mapped word acts on the image of a member as the image of the original cycle. -/
theorem formPerm_map_apply_of_mem
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (word : List α) (embed : α → β)
    (hnodup : (word.map embed).Nodup)
    (point : α) (hpoint : point ∈ word) :
    List.formPerm (word.map embed) (embed point) =
      embed (List.formPerm word point) := by
  obtain ⟨index, hindex, hget⟩ := List.mem_iff_getElem.mp hpoint
  have hmapIndex : index < (word.map embed).length := by
    simpa only [List.length_map] using hindex
  have hsource := List.formPerm_apply_getElem word
    (List.Nodup.of_map embed hnodup) index hindex
  have htarget := List.formPerm_apply_getElem (word.map embed)
    hnodup index hmapIndex
  have hnext : (index + 1) % word.length < word.length :=
    Nat.mod_lt _ (by omega)
  have hmapped : List.formPerm (word.map embed) (embed word[index]) =
      embed (word[(index + 1) % word.length]'hnext) := by
    simpa only [List.getElem_map, List.length_map] using htarget
  rw [← hget]
  exact hmapped.trans (congrArg embed hsource.symm)

end SymPlGH.Source.Permutation
