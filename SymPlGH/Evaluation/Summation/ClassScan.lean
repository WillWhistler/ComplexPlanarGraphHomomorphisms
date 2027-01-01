module

public import SymPlGH.Core.Finite.FiniteTernaryLabelClosure
public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# Scanning a list for first representatives of classes

The combinatorial part of the labelling lemma (Lemma 12.4, with access by a comparison on complete
tuples). A list is scanned once, keeping an entry
exactly when no earlier entry is equivalent to it. On a set where the
comparison is the kernel of a classifier `κ`, the kept entries have
distinct classes and every class of the list is kept.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Summation

open SymPlGH SymPlGH.Core

section Scan

variable {α : Type} (E : α → α → Bool)

/-- Keep an entry exactly when no earlier entry is equivalent to it. -/
def scanFirst (xs : List α) : List α :=
  ((xs.mapIdx fun i x => (i, x)).filter
    (fun p => !((xs.take p.1).any (fun y => E y p.2)))).map Prod.snd

/-- The indexed pairs of a list with one appended element. -/
theorem mapIdx_pair_append_singleton (xs : List α) (x : α) :
    (xs ++ [x]).mapIdx (fun i y => (i, y)) = xs.mapIdx (fun i y => (i, y)) ++ [(xs.length, x)] := by
  simp [List.mapIdx_append]

/-- The indices of the indexed pairs are below the length. -/
theorem fst_lt_of_mem_mapIdx_pair {xs : List α} {p : ℕ × α}
    (h : p ∈ xs.mapIdx (fun i y => (i, y))) : p.1 < xs.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.getElem_mapIdx]
  simpa using hi

/-- Scanning the empty list gives no representatives. -/
theorem scanFirst_nil : scanFirst E ([] : List α) = [] := rfl

/-- Scanning `xs ++ [x]` adds `x` if it is not equivalent to an earlier element. -/
theorem scanFirst_snoc (xs : List α) (x : α) :
    scanFirst E (xs ++ [x]) =
      scanFirst E xs ++ (if xs.any (fun y => E y x) then [] else [x]) := by
  unfold scanFirst
  rw [mapIdx_pair_append_singleton, List.filter_append, List.map_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro p hp
    have short := fst_lt_of_mem_mapIdx_pair hp
    rw [List.take_append_of_le_length (by omega)]
  · by_cases h : xs.any (fun y => E y x) = true
    · simp [h]
    · simp [h]

variable {Q : Type} (κ : α → Q) (good : α → Prop)

/-- The scan keeps entries of the list, one per class, and every class. -/
theorem scanFirst_spec
    (spec : ∀ u v, good u → good v → (E u v = true ↔ κ u = κ v))
    (xs : List α) (all : ∀ x ∈ xs, good x) :
    (∀ y ∈ scanFirst E xs, y ∈ xs) ∧ ((scanFirst E xs).map κ).Nodup ∧
      ∀ x ∈ xs, ∃ y ∈ scanFirst E xs, κ y = κ x := by
  induction xs using List.reverseRecOn with
  | nil => simp [scanFirst_nil]
  | append_singleton xs x ih =>
      have allXs : ∀ y ∈ xs, good y := fun y hy => all y (List.mem_append_left _ hy)
      have goodX : good x := all x (by simp)
      obtain ⟨sub, nodup, cover⟩ := ih allXs
      rw [scanFirst_snoc]
      by_cases seen : xs.any (fun y => E y x) = true
      · simp only [seen, ↓reduceIte, List.append_nil]
        obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp seen
        have same : κ y = κ x := (spec y x (allXs y hy) goodX).mp hyx
        refine ⟨fun z hz => List.mem_append_left _ (sub z hz), nodup, ?_⟩
        intro z hz
        rcases List.mem_append.mp hz with old | new
        · exact cover z old
        · rw [List.mem_singleton.mp new]
          obtain ⟨w, hw, hwy⟩ := cover y hy
          exact ⟨w, hw, hwy.trans same⟩
      · simp only [seen, ↓reduceIte, Bool.false_eq_true]
        refine ⟨?_, ?_, ?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with old | new
          · exact List.mem_append_left _ (sub z old)
          · rw [List.mem_singleton.mp new]; simp
        · rw [List.map_append, List.nodup_append]
          refine ⟨nodup, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton.mp hb]
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
          intro same
          apply seen
          exact List.any_eq_true.mpr ⟨z, sub z hz,
            (spec z x (allXs z (sub z hz)) goodX).mpr same⟩
        · intro z hz
          rcases List.mem_append.mp hz with old | new
          · obtain ⟨w, hw, hwz⟩ := cover z old
            exact ⟨w, List.mem_append_left _ hw, hwz⟩
          · rw [List.mem_singleton.mp new]
            exact ⟨x, by simp, rfl⟩

end Scan

end SymPlGH.Evaluation.Summation
