module

public import Mathlib.GroupTheory.Perm.List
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
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Pointwise action of fresh output-swap packets

For a packet whose transposition endpoints are pairwise distinct, a
value not named by the packet stays fixed; a value named as one
endpoint is sent to its mate by exactly that entry. These facts turn
a south-join permutation fold into a local successor table.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

/-- The entries of a later pair are distinct from those of an earlier pair. -/
def FreshPair (earlier later : α × α) : Prop :=
  later.1 ≠ earlier.1 ∧ later.1 ≠ earlier.2 ∧
    later.2 ≠ earlier.1 ∧ later.2 ≠ earlier.2

/-- Compose the transpositions of a packet onto a starting permutation, in order. -/
def swapFoldFrom
    (start : Equiv.Perm α) (packet : List (α × α)) :
    Equiv.Perm α :=
  packet.foldl (fun current entry =>
    swap entry.1 entry.2 * current) start

/-- A swap fold leaves a value that avoids all packet entries. -/
theorem swapFoldFrom_apply_of_avoids
    (start : Equiv.Perm α) (packet : List (α × α))
    (point value : α)
    (hstart : start point = value)
    (havoid : ∀ entry ∈ packet,
      value ≠ entry.1 ∧ value ≠ entry.2) :
    swapFoldFrom start packet point = value := by
  induction packet generalizing start with
  | nil => exact hstart
  | cons entry rest ih =>
      have hhead := havoid entry (by simp)
      have htail : ∀ item ∈ rest,
          value ≠ item.1 ∧ value ≠ item.2 := by
        intro item hitem
        exact havoid item (by simp [hitem])
      change swapFoldFrom
        (swap entry.1 entry.2 * start) rest point = value
      apply ih _
      · rw [Equiv.Perm.mul_apply, hstart]
        exact Equiv.swap_apply_of_ne_of_ne hhead.1 hhead.2
      · exact htail

/-- A fresh swap fold sends the first entry of a pair to its second. -/
theorem swapFoldFrom_apply_of_selected
    (start : Equiv.Perm α) (packet : List (α × α))
    (hpacket : packet.Pairwise FreshPair)
    (entry : α × α) (hentry : entry ∈ packet)
    (point : α) (hstart : start point = entry.1) :
    swapFoldFrom start packet point = entry.2 := by
  induction packet generalizing start with
  | nil => simp at hentry
  | cons head rest ih =>
      have hheadFresh := (List.pairwise_cons.mp hpacket).1
      have hrestFresh := (List.pairwise_cons.mp hpacket).2
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        have hmateAvoid : ∀ item ∈ rest,
            head.2 ≠ item.1 ∧ head.2 ≠ item.2 := by
          intro item hitem
          have hfresh := hheadFresh item hitem
          exact ⟨hfresh.2.1.symm, hfresh.2.2.2.symm⟩
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = head.2
        apply swapFoldFrom_apply_of_avoids _ _ _ _ ?_ hmateAvoid
        rw [Equiv.Perm.mul_apply, hstart]
        exact Equiv.swap_apply_left _ _
      · have hfresh := hheadFresh entry htail
        have hnew : (swap head.1 head.2 * start) point =
            entry.1 := by
          rw [Equiv.Perm.mul_apply, hstart]
          exact Equiv.swap_apply_of_ne_of_ne
            hfresh.1 hfresh.2.1
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = entry.2
        exact ih _ hrestFresh htail hnew

/-- A fresh swap fold sends the second entry of a pair to its first. -/
theorem swapFoldFrom_apply_of_selected_second
    (start : Equiv.Perm α) (packet : List (α × α))
    (hpacket : packet.Pairwise FreshPair)
    (entry : α × α) (hentry : entry ∈ packet)
    (point : α) (hstart : start point = entry.2) :
    swapFoldFrom start packet point = entry.1 := by
  induction packet generalizing start with
  | nil => simp at hentry
  | cons head rest ih =>
      have hheadFresh := (List.pairwise_cons.mp hpacket).1
      have hrestFresh := (List.pairwise_cons.mp hpacket).2
      rcases List.mem_cons.mp hentry with heq | htail
      · subst entry
        have hmateAvoid : ∀ item ∈ rest,
            head.1 ≠ item.1 ∧ head.1 ≠ item.2 := by
          intro item hitem
          have hfresh := hheadFresh item hitem
          exact ⟨hfresh.1.symm, hfresh.2.2.1.symm⟩
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = head.1
        apply swapFoldFrom_apply_of_avoids _ _ _ _ ?_ hmateAvoid
        rw [Equiv.Perm.mul_apply, hstart]
        exact Equiv.swap_apply_right _ _
      · have hfresh := hheadFresh entry htail
        have hnew : (swap head.1 head.2 * start) point =
            entry.2 := by
          rw [Equiv.Perm.mul_apply, hstart]
          exact Equiv.swap_apply_of_ne_of_ne
            hfresh.2.2.1 hfresh.2.2.2
        change swapFoldFrom
          (swap head.1 head.2 * start) rest point = entry.1
        exact ih _ hrestFresh htail hnew

end SymPlGH.Source.Permutation
