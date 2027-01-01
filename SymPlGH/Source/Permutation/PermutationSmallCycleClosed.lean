module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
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
public import Mathlib.Logic.Equiv.Sigma
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Exact small cycles exclude all other orbit points

The face-count lower bound needs to know that a displayed closed
three- or four-point cycle cannot secretly share an orbit with a
different marked point. These lemmas work on an arbitrary carrier,
including the infinite raw `(cell, side)` address space.
-/

@[expose] public section

namespace SymPlGH.Source.Permutation

open Equiv Equiv.Perm

/-- A set closed under the permutation and its inverse contains the cycle of its points. -/
theorem sameCycle_mem_of_biClosed
    {α : Type*} (permutation : Equiv.Perm α) (closed : Set α)
    (hforward : ∀ point ∈ closed, permutation point ∈ closed)
    (hbackward : ∀ point ∈ closed,
      permutation.symm point ∈ closed)
    (first second : α) (hfirst : first ∈ closed)
    (hcycle : permutation.SameCycle first second) :
    second ∈ closed := by
  obtain ⟨power, hpower⟩ := hcycle
  rw [← hpower]
  have hrun : ∀ exponent : ℤ,
      (permutation ^ exponent) first ∈ closed := by
    intro exponent
    induction exponent using Int.induction_on with
    | zero => simpa using hfirst
    | succ exponent ih =>
        have hstep : (permutation ^ ((exponent : ℤ) + 1)) first =
            permutation ((permutation ^ (exponent : ℤ)) first) := by
          rw [show (exponent : ℤ) + 1 = 1 + exponent by omega,
            zpow_add, zpow_one]
          rfl
        rw [hstep]
        exact hforward _ ih
    | pred exponent ih =>
        have hstep : (permutation ^ (-(exponent : ℤ) - 1)) first =
            permutation.symm ((permutation ^ (-(exponent : ℤ))) first) := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one]
          rfl
        rw [hstep]
        exact hbackward _ ih
  exact hrun power

/-- Every point in a three-cycle is one of its three points. -/
theorem sameCycle_mem_three
    {α : Type*} (permutation : Equiv.Perm α)
    (first second third point : α)
    (hfirst : permutation first = second)
    (hsecond : permutation second = third)
    (hthird : permutation third = first)
    (hcycle : permutation.SameCycle first point) :
    point = first ∨ point = second ∨ point = third := by
  let closed : Set α := {point | point = first ∨
    point = second ∨ point = third}
  have hforward : ∀ value ∈ closed,
      permutation value ∈ closed := by
    intro value hvalue
    rcases hvalue with rfl | rfl | rfl
    · exact Or.inr (Or.inl hfirst)
    · exact Or.inr (Or.inr hsecond)
    · exact Or.inl hthird
  have hbackward : ∀ value ∈ closed,
      permutation.symm value ∈ closed := by
    intro value hvalue
    rcases hvalue with rfl | rfl | rfl
    · exact Or.inr (Or.inr (by rw [← hthird]; simp))
    · exact Or.inl (by rw [← hfirst]; simp)
    · exact Or.inr (Or.inl (by rw [← hsecond]; simp))
  exact sameCycle_mem_of_biClosed permutation closed
    hforward hbackward first point (Or.inl rfl) hcycle

/-- Every point in a four-cycle is one of its four points. -/
theorem sameCycle_mem_four
    {α : Type*} (permutation : Equiv.Perm α)
    (first second third fourth point : α)
    (hfirst : permutation first = second)
    (hsecond : permutation second = third)
    (hthird : permutation third = fourth)
    (hfourth : permutation fourth = first)
    (hcycle : permutation.SameCycle first point) :
    point = first ∨ point = second ∨ point = third ∨
      point = fourth := by
  let closed : Set α := {point | point = first ∨
    point = second ∨ point = third ∨ point = fourth}
  have hforward : ∀ value ∈ closed,
      permutation value ∈ closed := by
    intro value hvalue
    rcases hvalue with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl hfirst)
    · exact Or.inr (Or.inr (Or.inl hsecond))
    · exact Or.inr (Or.inr (Or.inr hthird))
    · exact Or.inl hfourth
  have hbackward : ∀ value ∈ closed,
      permutation.symm value ∈ closed := by
    intro value hvalue
    rcases hvalue with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (by rw [← hfourth]; simp)))
    · exact Or.inl (by rw [← hfirst]; simp)
    · exact Or.inr (Or.inl (by rw [← hsecond]; simp))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hthird]; simp)))
  exact sameCycle_mem_of_biClosed permutation closed
    hforward hbackward first point (Or.inl rfl) hcycle

end SymPlGH.Source.Permutation
