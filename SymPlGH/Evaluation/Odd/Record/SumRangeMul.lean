module

public import Mathlib.Algebra.BigOperators.Intervals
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
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Sums over a range of products

A sum over the numbers below `a b` is the double sum over the numbers `j < a` and `m < b` at `j + a m`
(`sum_range_mul_eq`): the radix splitting of the codes of the physical edges and of the bonds of a tree.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Record

open scoped BigOperators

/-- A sum over `range (a * b)` splits as a double sum over `j + a * m`. -/
theorem sum_range_mul_eq {M : Type} [AddCommMonoid M] (a : ℕ) (g : ℕ → M) :
    ∀ b : ℕ, ∑ J ∈ Finset.range (a * b), g J = ∑ j ∈ Finset.range a, ∑ m ∈ Finset.range b, g (j + a * m)
  | 0 => by simp
  | b + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_mul_eq a g b]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]

end SymPlGH.Evaluation.Odd.Record
