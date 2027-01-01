module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Basic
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
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Reorderings of nested finite sums

Three nested finite sums over finite types may be taken in the rotated order (`sum3_rot`, the last sum first) and in
the reversed order (`sum3_rev`); four nested sums with the last two first (`sum_perm4`). The values lie in any
commutative additive monoid.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open scoped BigOperators

/-- A triple finite sum can be cyclically reordered. -/
theorem sum3_rot {α β γ R : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (F : α → β → γ → R) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- A triple finite sum can be reversed. -/
theorem sum3_rev {α β γ R : Type} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R]
    (F : α → β → γ → R) : ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
  rw [sum3_rot]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- A permutation of four finite sums. -/
theorem sum_perm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {M : Type*} [AddCommMonoid M]
    (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc _ = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

end SymPlGH.Evaluation.Ordinary
