module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.Ring.Nat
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
public import Batteries.Tactic.PermuteGoals
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.GroupWithZero.Commute
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Data.Prod.Basic
public import Mathlib.Data.Sum.Basic
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Sums of affine maps over a list

The sum over a list of `c * f a + d` is `c` times the sum of `f` plus `d` per entry (`sum_map_mul_add`); with `c = 1`,
the sum of `f a + d` (`sum_map_add_const`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Core

/-- A sum of `f` plus a constant over a list. -/
theorem sum_map_add_const {α : Type*} (f : α → ℕ) (c : ℕ) (l : List α) :
    (l.map fun a => f a + c).sum = (l.map f).sum + c * l.length := by
  rw [List.sum_map_add, List.map_const', List.sum_replicate_nat, Nat.mul_comm]

/-- A sum of affine functions over a list. -/
theorem sum_map_mul_add {α : Type*} (l : List α) (f : α → ℕ) (c d : ℕ) :
    (l.map fun a => c * f a + d).sum = c * (l.map f).sum + d * l.length := by
  rw [sum_map_add_const, List.sum_map_mul_left l f c]

end SymPlGH.Core
