module

public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Indexes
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
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.GRewrite
public import Mathlib.Tactic.TypeStar

/-!
# Physical strict-upper-triangular index pairs

An indexed coefficient word is strictly increasing in its physical
indices. Filtering its full Cartesian square by `left index < right
index` therefore yields the recursive head-to-tail pair list used by
the quadratic word formula.
-/

@[expose] public section

namespace SymPlGH.Core

variable {α : Type*}

/-- All strict-upper-triangular pairs from a physically indexed word. -/
def physicalUpperPairs (indexed : List (ℕ × α)) :
    List (α × α) :=
  ((indexed.flatMap fun left =>
      indexed.map fun right => (left, right)).filter
        (fun pair => decide (pair.1.1 < pair.2.1))).map
          fun pair => (pair.1.2, pair.2.2)

/-- The same pair order expressed by recursive head-to-tail rows. -/
def recursiveUpperPairs : List α → List (α × α)
  | [] => []
  | head :: tail =>
      (tail.map fun right => (head, right)) ++
        recursiveUpperPairs tail

/-- Zero-based enumeration has strictly increasing physical indices. -/
theorem pairwise_enumerated_indices (word : List α) :
    (word.mapIdx fun index entry =>
      (index, entry)).Pairwise
        (fun left right => left.1 < right.1) := by
  rw [List.mapIdx_eq_ofFn, List.pairwise_ofFn]
  intro i j hij
  exact hij

/-- A strictly increasing indexed word has exactly the recursive
strict-upper-triangular pair list after erasing the indices. -/
theorem physicalUpperPairs_eq_recursiveUpperPairs
    (indexed : List (ℕ × α))
    (hsorted : indexed.Pairwise
      (fun left right => left.1 < right.1)) :
    physicalUpperPairs indexed =
      recursiveUpperPairs (indexed.map Prod.snd) := by
  induction indexed with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨hhead, htail⟩ :=
        List.pairwise_cons.mp hsorted
      have hheadRight : ∀ right ∈ tail,
          decide (head.1 < right.1) = true := by
        intro right hright
        simp [hhead right hright]
      have htailLeft : ∀ left ∈ tail,
          decide (left.1 < head.1) = false := by
        intro left hleft
        simp
        exact Nat.le_of_lt (hhead left hleft)
      have hfirst :
          (List.filter
            (fun pair : (ℕ × α) × (ℕ × α) =>
              decide (pair.1.1 < pair.2.1))
            (tail.map fun right => (head, right))) =
              tail.map fun right => (head, right) := by
        apply List.filter_eq_self.mpr
        intro pair hpair
        obtain ⟨right, hright, rfl⟩ :=
          List.mem_map.mp hpair
        exact hheadRight right hright
      have hdrop :
          (List.filter
            (fun pair : (ℕ × α) × (ℕ × α) =>
              decide (pair.1.1 < pair.2.1))
            (tail.flatMap fun left =>
              (left, head) ::
                tail.map fun right => (left, right))) =
          List.filter
            (fun pair : (ℕ × α) × (ℕ × α) =>
              decide (pair.1.1 < pair.2.1))
            (tail.flatMap fun left =>
              tail.map fun right => (left, right)) := by
        rw [List.filter_flatMap, List.filter_flatMap]
        apply List.flatMap_congr
        intro left hleft
        simp [htailLeft left hleft]
      simp only [physicalUpperPairs,
        recursiveUpperPairs,
        List.map_cons, List.flatMap_cons,
        List.map_append, List.filter_append]
      rw [List.filter_cons]
      simp only [show decide (head.1 < head.1) = false from by simp,
        Bool.false_eq_true, ↓reduceIte]
      rw [hfirst, hdrop]
      simp only [List.map_map, Function.comp_def]
      rw [← ih htail]
      rfl

/-- Mapping values commutes with the recursive ordered pair list. -/
theorem recursiveUpperPairs_map
    {β : Type*} (word : List α) (f : α → β) :
    recursiveUpperPairs (word.map f) =
      (recursiveUpperPairs word).map
        (fun pair => (f pair.1, f pair.2)) := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
      simp [recursiveUpperPairs, ih,
        List.map_map, Function.comp_def]

/-- Retaining each full indexed entry as its value recovers the
recursive indexed pair list, so later table reads can still use both
physical indices. -/
theorem physicalUpperPairs_withIndices
    (indexed : List (ℕ × α))
    (hsorted : indexed.Pairwise
      (fun left right => left.1 < right.1)) :
    physicalUpperPairs
        (indexed.map fun entry => (entry.1, entry)) =
      recursiveUpperPairs indexed := by
  have hsortedDuplicated :
      (indexed.map fun entry =>
        (entry.1, entry)).Pairwise
          (fun left right => left.1 < right.1) :=
    hsorted.map (fun entry => (entry.1, entry))
      (by intro left right h; exact h)
  have hresult := physicalUpperPairs_eq_recursiveUpperPairs
    _ hsortedDuplicated
  simpa [List.map_map, Function.comp_def] using hresult

/-- Duplicating an index only to retain the original entry as the
value leaves the physical filtered Cartesian list unchanged. -/
theorem physicalUpperPairs_withIndices_eq_filtered
    (indexed : List (ℕ × α)) :
    physicalUpperPairs
        (indexed.map fun entry => (entry.1, entry)) =
      (indexed.flatMap fun left =>
        indexed.map fun right => (left, right)).filter
          (fun pair => decide
            (pair.1.1 < pair.2.1)) := by
  let duplicate : (ℕ × α) → ℕ × (ℕ × α) :=
    fun entry => (entry.1, entry)
  let duplicatePair :
      ((ℕ × α) × (ℕ × α)) →
        ((ℕ × (ℕ × α)) ×
          (ℕ × (ℕ × α))) :=
    fun pair => (duplicate pair.1, duplicate pair.2)
  let pairs : List ((ℕ × α) × (ℕ × α)) :=
    indexed.flatMap fun left =>
      indexed.map fun right => (left, right)
  have hpairs :
      (indexed.map duplicate).flatMap
          (fun left =>
            (indexed.map duplicate).map
              fun right => (left, right)) =
        pairs.map duplicatePair := by
    simp [pairs, duplicatePair,
      List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def]
  change ((List.filter
      (fun pair :
        (ℕ × (ℕ × α)) × (ℕ × (ℕ × α)) =>
        decide (pair.1.1 < pair.2.1))
      ((indexed.map duplicate).flatMap
        fun left => (indexed.map duplicate).map
          fun right => (left, right))).map
        fun pair => (pair.1.2, pair.2.2)) =
    pairs.filter (fun pair =>
      decide (pair.1.1 < pair.2.1))
  rw [hpairs, List.filter_map]
  simp [duplicate, duplicatePair,
    Function.comp_def]

end SymPlGH.Core
