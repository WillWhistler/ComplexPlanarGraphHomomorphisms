module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Count
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Order.GroupWithZero.Action.Synonym
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.Indexes
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Class agreement in a counted Ising diamond

A product of the integer Ising weights rules out a nontrivial
Ising component at certain class multiplicities. A diamond taking
only zero and its diagonal count records one common partition.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped BigOperators Classical

/-- Agreement means that the two label maps induce the same
partition of the original row set. -/
def SamePartition {X A B : Type*} (first : X → A) (second : X → B) : Prop :=
  ∀ x y, first x = first y ↔ second x = second y

/-- A counted support component with the integer weights and row-sum
equation of the Ising normal form. -/
structure ClassDiamondIsingComponent {X : Type*} (count : X → X → ℕ) (m : ℕ) where
  carrier : Set X
  twins : ℕ
  bits : ℕ
  coordinates : carrier ≃ Fin twins × (Fin bits → Bool)
  ratio : Fin bits → ℝ
  numerator : Fin bits → ℕ
  beta : ℕ
  positive : ∀ i, 0 < numerator i
  below : ∀ i, numerator i < m
  numerator_eq : ∀ i, (numerator i : ℝ) = (m : ℝ) * ratio i
  product_eq : (∏ i, (m + numerator i)) = 2 ^ beta * m ^ bits
  entries : ∀ x y : carrier, (count x y : ℝ) = (m : ℝ) *
    ∏ i : Fin bits, if (coordinates x).2 i = (coordinates y).2 i then 1 else ratio i

end SymPlGH.TwoSorted
