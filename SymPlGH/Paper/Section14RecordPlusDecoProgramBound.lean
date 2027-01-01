module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Range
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
public import Mathlib.Algebra.Order.Monoid.OrderDual
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# A node used at most once below its readers keeps the sizes additive

A list is written one entry after the other; the size of each new entry is at most its own part `L k` and the sizes
of the earlier entries it reads (`refs k`). When every entry is read at most once, and only by later entries, every
entry has size at most the sum of the own parts (`linear_size_le`): the readers of an entry consume it, so the sizes
of the entries not yet read never exceed the own parts so far.
-/

@[expose] public section

namespace SymPlGH.Paper.Section14Record

open scoped BigOperators

variable (μ : ℕ → ℕ) (refs : ℕ → List ℕ) (L : ℕ → ℕ)

/-- The entries read by the first `k` entries. -/
def readBy (k : ℕ) : List ℕ := (List.range k).flatMap refs

/-- **The sizes of the entries not yet read** after the first `k` entries. -/
noncomputable def unread (k : ℕ) : ℕ := ∑ j ∈ (Finset.range k).filter (fun j => j ∉ readBy refs k), μ j

theorem readBy_succ (k : ℕ) : readBy refs (k + 1) = readBy refs k ++ refs k := by
  simp [readBy, List.range_succ, List.flatMap_append]

theorem readBy_sublist (m : ℕ) : ∀ n, m ≤ n → (readBy refs m).Sublist (readBy refs n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact List.Sublist.refl _
  | succ n _ ih => rw [readBy_succ]; exact ih.trans (List.sublist_append_left _ _)

/-- **Every entry is at most the sum of the own parts**, when each entry is read at most once and only by later
entries. -/
theorem linear_size_le (n : ℕ)
    (hstep : ∀ k < n, μ k ≤ L k + ((refs k).map μ).sum)
    (hlin : ∀ j, ((readBy refs n).count j) ≤ 1)
    (hback : ∀ k < n, ∀ a ∈ refs k, a < k) :
    ∀ k ≤ n, unread μ refs k ≤ ∑ i ∈ Finset.range k, L i ∧ ∀ j < k, μ j ≤ ∑ i ∈ Finset.range k, L i := by
  intro k
  induction k with
  | zero => intro _; simp [unread]
  | succ k ih =>
      intro hk
      obtain ⟨hU, hM⟩ := ih (by omega)
      have hkn : k < n := by omega
      -- the entries read by `k` are distinct, unread so far, and earlier
      have hpre : ∀ j, (readBy refs (k + 1)).count j ≤ 1 := fun j =>
        ((readBy_sublist refs (k + 1) n hk).count_le j).trans (hlin j)
      have hnodup : (refs k).Nodup := by
        rw [List.nodup_iff_count_le_one]
        intro j
        have := hpre j
        rw [readBy_succ, List.count_append] at this
        omega
      have hfresh : ∀ a ∈ refs k, a ∉ readBy refs k := by
        intro a ha hr
        have := hpre a
        rw [readBy_succ, List.count_append] at this
        have h1 := List.count_pos_iff.mpr hr
        have h2 := List.count_pos_iff.mpr ha
        omega
      have hsub : (refs k).toFinset ⊆ (Finset.range k).filter (fun j => j ∉ readBy refs k) := by
        intro a ha
        rw [List.mem_toFinset] at ha
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨hback k hkn a ha, hfresh a ha⟩
      have hsumref : ((refs k).map μ).sum = ∑ a ∈ (refs k).toFinset, μ a := by
        rw [List.sum_toFinset _ hnodup]
      have hread : ((refs k).map μ).sum ≤ unread μ refs k := by
        rw [hsumref, unread]
        exact Finset.sum_le_sum_of_subset hsub
      have hmk : μ k ≤ L k + unread μ refs k := (hstep k hkn).trans (by omega)
      refine ⟨?_, ?_⟩
      · -- the new unread set: the old one without the entries read by `k`, with `k`
        have hset : (Finset.range (k + 1)).filter (fun j => j ∉ readBy refs (k + 1)) ⊆
            insert k (((Finset.range k).filter (fun j => j ∉ readBy refs k)) \ (refs k).toFinset) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, readBy_succ, List.mem_append, not_or] at hj
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
          by_cases hjk : j = k
          · exact Or.inl hjk
          · exact Or.inr ⟨⟨by omega, hj.2.1⟩, hj.2.2⟩
        have h1 : unread μ refs (k + 1) ≤ μ k + ∑ j ∈ ((Finset.range k).filter (fun j => j ∉ readBy refs k)) \
            (refs k).toFinset, μ j := by
          unfold unread
          have hk' : k ∉ ((Finset.range k).filter (fun j => j ∉ readBy refs k)) \ (refs k).toFinset := by
            simp
          calc _ ≤ ∑ j ∈ insert k (((Finset.range k).filter (fun j => j ∉ readBy refs k)) \ (refs k).toFinset), μ j :=
                Finset.sum_le_sum_of_subset hset
            _ = _ := Finset.sum_insert hk'
        have h2 : ∑ j ∈ ((Finset.range k).filter (fun j => j ∉ readBy refs k)) \ (refs k).toFinset, μ j +
            ((refs k).map μ).sum = unread μ refs k := by
          rw [hsumref, unread, Finset.sum_sdiff hsub]
        have hs := hstep k hkn
        rw [Finset.sum_range_succ]
        omega
      · intro j hj
        rw [Finset.sum_range_succ]
        by_cases hjk : j = k
        · subst hjk; omega
        · have := hM j (by omega); omega

end SymPlGH.Paper.Section14Record
