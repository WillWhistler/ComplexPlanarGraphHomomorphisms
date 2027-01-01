module

public import SymPlGH.Paper.Section14RecordMoveWBReroot
public import SymPlGH.Paper.Section14RecordNorm

/-!
# The keys of the trees after the normal form and after re-rooting (proof of Lemma 14.23)

The keys of the crossings and readout leaves of all trees of a record are distinct. The normal form keeps the keys
of a tree or replaces them by fresh keys, written from the next fresh key on (`RTree.norm_keys`); re-rooting moves
the keys of the crossings on the path to `b + key` (`RTree.keys_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

/-! ## The normal form -/

theorem RForest.keys_of_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).keys = ts.flatMap RTree.keys
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.keys, RForest.keys_of_ofTrees ts]

theorem RForest.ofTrees_of_trees : ∀ cs : RForest, RForest.ofTrees cs.trees = cs
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.ofTrees, RForest.ofTrees_of_trees rest]

/-- **The keys after a crossing over a tree**: the key of the crossing, the keys of the tree, or fresh keys. -/
theorem RTree.crossOn_keys (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) (hnd : c.keys.Nodup)
    (hk : key ∉ c.keys) (hlt : ∀ κ ∈ c.keys, κ < s.2) :
    (RTree.crossOn key p inv c s).1.keys.Nodup ∧
      (∀ κ ∈ (RTree.crossOn key p inv c s).1.keys, κ = key ∨ κ ∈ c.keys ∨
        s.2 ≤ κ ∧ κ < (RTree.crossOn key p inv c s).2.1.2) ∧
      s.2 ≤ (RTree.crossOn key p inv c s).2.1.2 := by
  match c with
  | .equality .nil =>
    simp [RTree.crossOn, RTree.keys, RForest.keys]
  | .crossing k₂ p₂ inv₂ c₂ =>
    simp only [RTree.keys, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hlt
    simp only [RTree.crossOn, RTree.keys, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun h => Nat.lt_irrefl _ (hlt.2 _ h), hnd.2⟩, ⟨by omega, fun κ hκ => Or.inr (Or.inl (Or.inr hκ))⟩, by omega⟩
  | .readout kr k z d =>
    simp [RTree.crossOn, RTree.keys]
  | .equality (.cons t rest) =>
    simp only [RTree.crossOn, RTree.keys, List.nodup_cons, List.mem_cons]
    exact ⟨⟨hk, hnd⟩, fun κ hκ => by rcases hκ with h | h; exact Or.inl h; exact Or.inr (Or.inl h), le_refl _⟩
  | .corner c =>
    simp [RTree.crossOn, RTree.keys]

theorem RTree.spliceOne_keys (t : RTree) : t.spliceOne.flatMap RTree.keys = t.keys := by
  cases t with
  | equality cs =>
    simp only [RTree.spliceOne, RTree.keys]
    rw [← RForest.keys_of_ofTrees, RForest.ofTrees_of_trees]
  | _ => simp [RTree.spliceOne]

theorem RTree.collapse_keys (ts : List RTree) : (RTree.collapse ts).keys = ts.flatMap RTree.keys := by
  match ts with
  | [] => rfl
  | [t] => simp [RTree.collapse]
  | t :: u :: ts => simp only [RTree.collapse, RTree.keys]; exact RForest.keys_of_ofTrees _

mutual
/-- **The keys after the normal form**: distinct, each a key of the tree or a fresh key from the next fresh key on;
the next fresh key grows. -/
theorem RTree.norm_keys : ∀ (t : RTree) (s : WordProgram × ℕ), t.keys.Nodup → (∀ κ ∈ t.keys, κ < s.2) →
    (t.norm s).1.keys.Nodup ∧ (∀ κ ∈ (t.norm s).1.keys, κ ∈ t.keys ∨ s.2 ≤ κ ∧ κ < (t.norm s).2.1.2) ∧
      s.2 ≤ (t.norm s).2.1.2
  | .equality cs, s, hnd, hlt => by
    simp only [RTree.keys] at hnd hlt
    obtain ⟨h₁, h₂, h₃⟩ := RForest.norm_keys cs s hnd hlt
    simp only [RTree.norm, RTree.collapse_keys, RTree.keys]
    exact ⟨h₁, h₂, h₃⟩
  | .crossing key p inv c, s, hnd, hlt => by
    simp only [RTree.keys, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hnd hlt
    obtain ⟨c₁, c₂, c₃⟩ := RTree.norm_keys c s hnd.2 hlt.2
    have hk : key ∉ (c.norm s).1.keys := fun h => by
      rcases c₂ key h with h' | h'
      · exact hnd.1 h'
      · omega
    have hlt' : ∀ κ ∈ (c.norm s).1.keys, κ < (c.norm s).2.1.2 := fun κ hκ => by
      rcases c₂ κ hκ with h' | h'
      · have := hlt.2 κ h'; omega
      · exact h'.2
    obtain ⟨o₁, o₂, o₃⟩ := RTree.crossOn_keys key p inv (c.norm s).1 (c.norm s).2.1 c₁ hk hlt'
    simp only [RTree.norm, RTree.keys, List.mem_cons]
    refine ⟨o₁, fun κ hκ => ?_, by omega⟩
    rcases o₂ κ hκ with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases c₂ κ h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h'.1, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  | .readout _ _ _ _, s, hnd, _ => ⟨hnd, fun κ hκ => Or.inl hκ, le_refl _⟩
  | .corner _, s, hnd, _ => ⟨hnd, fun κ hκ => Or.inl hκ, le_refl _⟩

/-- **The keys after the normal form of a forest.** -/
theorem RForest.norm_keys : ∀ (cs : RForest) (s : WordProgram × ℕ), cs.keys.Nodup → (∀ κ ∈ cs.keys, κ < s.2) →
    ((cs.norm s).1.flatMap RTree.keys).Nodup ∧
      (∀ κ ∈ (cs.norm s).1.flatMap RTree.keys, κ ∈ cs.keys ∨ s.2 ≤ κ ∧ κ < (cs.norm s).2.1.2) ∧
      s.2 ≤ (cs.norm s).2.1.2
  | .nil, s, _, _ => by simp [RForest.norm]
  | .cons t rest, s, hnd, hlt => by
    simp only [RForest.keys, List.nodup_append, List.mem_append] at hnd hlt
    obtain ⟨t₁, t₂, t₃⟩ := RTree.norm_keys t s hnd.1 fun κ h => hlt κ (Or.inl h)
    have hlt' : ∀ κ ∈ rest.keys, κ < (t.norm s).2.1.2 := fun κ h => by have := hlt κ (Or.inr h); omega
    obtain ⟨r₁, r₂, r₃⟩ := RForest.norm_keys rest (t.norm s).2.1 hnd.2.1 hlt'
    simp only [RForest.norm, List.flatMap_append, RTree.spliceOne_keys, List.nodup_append, List.mem_append,
      RForest.keys]
    refine ⟨⟨t₁, r₁, fun a ha b hb hab => ?_⟩, fun κ hκ => ?_, by omega⟩
    · subst hab
      rcases t₂ a ha with h | h <;> rcases r₂ a hb with h' | h'
      · exact hnd.2.2 a h a h' rfl
      · have := hlt a (Or.inl h); omega
      · have := hlt a (Or.inr h'); omega
      · omega
    · rcases hκ with h | h
      · rcases t₂ κ h with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr ⟨h'.1, by omega⟩
      · rcases r₂ κ h with h' | h'
        · exact Or.inl (Or.inr h')
        · exact Or.inr ⟨by omega, h'.2⟩
end

/-! ## Re-rooting -/

theorem RForest.trees_keys (cs : RForest) : cs.trees.flatMap RTree.keys = cs.keys := by
  rw [← RForest.keys_of_ofTrees, RForest.ofTrees_of_trees]

theorem flatMap_reverse_perm {α β : Type} (f : α → List β) : ∀ l : List α, (l.reverse.flatMap f).Perm (l.flatMap f)
  | [] => List.Perm.refl _
  | a :: l => by
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ((flatMap_reverse_perm f l).append_right _).trans List.perm_append_comm

/-- A permutation of lists of naturals, checked by counting. -/
theorem perm_of_count {l l' : List ℕ} (h : ∀ a, l.count a = l'.count a) : l.Perm l' := List.perm_iff_count.mpr h

mutual
/-- **The keys of a re-rooted tree**: the keys of the tree split into those kept and those of the crossings on the
path, which move to `b + key`, followed by the keys of the tree attached at the old root. -/
theorem RTree.keys_rerootIn (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    ∃ l₁ l₂ : List ℕ, t.keys.Perm (l₁ ++ l₂) ∧
      (t.rerootIn b k H).keys.Perm (l₁ ++ l₂.map (b + ·) ++ H.keys)
  | .equality cs, H, hk => by
    obtain ⟨l₁, l₂, h₁, h₂⟩ := RForest.keys_rerootIn b k cs H [] hk
    exact ⟨l₁, l₂, by simpa [RTree.keys] using h₁, by simpa [RTree.rerootIn] using h₂⟩
  | .crossing key p inv c, H, hk => by
    obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn b k c (.crossing (b + key) p (!inv) H) hk
    refine ⟨l₁, key :: l₂, ?_, ?_⟩
    · simp only [RTree.keys]
      refine (h₁.cons key).trans (perm_of_count fun x => ?_)
      simp only [List.count_cons, List.count_append]; omega
    · simp only [RTree.rerootIn]
      refine h₂.trans (perm_of_count fun x => ?_)
      simp only [RTree.keys, List.map_cons, List.count_cons, List.count_append]; omega
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => ⟨[], [], by simp [RTree.keys], by simp [RTree.rerootIn]⟩

/-- The keys of a forest re-rooted, with the trees `pre` already passed. -/
theorem RForest.keys_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    ∃ l₁ l₂ : List ℕ, (cs.keys ++ pre.flatMap RTree.keys).Perm (l₁ ++ l₂) ∧
      (RForest.rerootIn b k cs H pre).keys.Perm (l₁ ++ l₂.map (b + ·) ++ H.keys)
  | .nil, H, pre, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn]
    split
    · rename_i ht
      obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) ht
      have hrev := flatMap_reverse_perm RTree.keys pre
      refine ⟨l₁ ++ rest.keys ++ pre.flatMap RTree.keys, l₂, ?_, ?_⟩
      · simp only [RForest.keys]
        have c₁ := h₁.count_eq
        refine perm_of_count fun x => ?_
        have := c₁ x
        simp only [List.count_append] at this ⊢; omega
      · refine h₂.trans (perm_of_count fun x => ?_)
        have c₂ := hrev.count_eq x
        simp only [RTree.keys, RForest.keys_of_ofTrees, List.flatMap_append, List.flatMap_cons, RForest.trees_keys,
          List.count_append] at c₂ ⊢
        omega
    · rename_i ht
      have hk' : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left ht
      obtain ⟨l₁, l₂, h₁, h₂⟩ := RForest.keys_rerootIn b k rest H (t :: pre) hk'
      refine ⟨l₁, l₂, ?_, h₂⟩
      refine List.Perm.trans (perm_of_count fun x => ?_) h₁
      simp only [RForest.keys, List.flatMap_cons, List.count_append]; omega
end

end SymPlGH.Paper.Section14Record
