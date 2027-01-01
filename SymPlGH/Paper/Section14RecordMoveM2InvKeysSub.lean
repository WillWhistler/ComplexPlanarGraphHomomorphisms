module

public import SymPlGH.Paper.Section14RecordMoveM2InvEntries
public import SymPlGH.Paper.Section14RecordNormSpec

/-!
# The keys of re-rooted trees and of the normal form, as sub-multisets (proof of Lemma 14.23)

Re-rooting at a corner leaf that may be missing keeps at most the keys of the tree, those of the crossings on the path
moved to `b + key`, and the keys of the attached tree (`RTree.keys_rerootIn_subperm`). The normal form keeps keys of
the tree or writes fresh ones (`RTree.norm_keys_sub`), and its steps name keys of the tree or fresh keys
(`RTree.norm_touched'`), with no condition on the keys. The items of a tree name its keys (`RTree.ritems_key_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct

theorem nodup_of_subperm_nat {l₁ l₂ : List ℕ} (h : List.Subperm l₁ l₂) (hn : l₂.Nodup) : l₁.Nodup := by
  obtain ⟨l, hp, hs⟩ := h
  exact hp.nodup_iff.mp (hn.sublist hs)

theorem subperm_of_count {l₁ l₂ : List ℕ} (h : ∀ a, l₁.count a ≤ l₂.count a) : List.Subperm l₁ l₂ :=
  List.subperm_ext_iff.mpr fun x _ => h x

mutual
/-- **The keys of a re-rooted tree, at most**: those of the tree split into kept ones and the ones moved to
`b + key`, then those of the attached tree. -/
theorem RTree.keys_rerootIn_subperm (b k : ℕ) : ∀ (t H : RTree),
    ∃ l₁ l₂ : List ℕ, t.keys.Perm (l₁ ++ l₂) ∧ List.Subperm (t.rerootIn b k H).keys (l₁ ++ l₂.map (b + ·) ++ H.keys)
  | .equality cs, H => by
    obtain ⟨l₁, l₂, h₁, h₂⟩ := RForest.keys_rerootIn_subperm b k cs H []
    exact ⟨l₁, l₂, by simpa [RTree.keys] using h₁, by simpa [RTree.rerootIn] using h₂⟩
  | .crossing key p inv c, H => by
    obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn_subperm b k c (.crossing (b + key) p (!inv) H)
    refine ⟨l₁, key :: l₂, ?_, ?_⟩
    · simp only [RTree.keys]
      refine (h₁.cons key).trans (perm_of_count fun x => ?_)
      simp only [List.count_cons, List.count_append]; omega
    · simp only [RTree.rerootIn]
      refine h₂.trans (subperm_of_count fun x => ?_)
      simp only [RTree.keys, List.map_cons, List.count_cons, List.count_append]; omega
  | .readout key _ _ _, H => ⟨[key], [], by simp [RTree.keys], by
      simp only [RTree.rerootIn, List.map_nil, List.append_nil]
      exact subperm_of_count fun x => by simp only [List.count_append]; omega⟩
  | .corner _, H => ⟨[], [], by simp [RTree.keys], by simpa [RTree.rerootIn] using List.Subperm.refl H.keys⟩

/-- The keys of a re-rooted forest, at most. -/
theorem RForest.keys_rerootIn_subperm (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    ∃ l₁ l₂ : List ℕ, (cs.keys ++ pre.flatMap RTree.keys).Perm (l₁ ++ l₂) ∧
      List.Subperm (RForest.rerootIn b k cs H pre).keys (l₁ ++ l₂.map (b + ·) ++ H.keys)
  | .nil, H, pre => ⟨pre.flatMap RTree.keys, [], by simp [RForest.keys], by
      simp only [RForest.rerootIn, List.map_nil, List.append_nil]
      exact subperm_of_count fun x => by simp only [List.count_append]; omega⟩
  | .cons t rest, H, pre => by
    simp only [RForest.rerootIn]
    split
    · obtain ⟨l₁, l₂, h₁, h₂⟩ := RTree.keys_rerootIn_subperm b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse)))
      have hrev := flatMap_reverse_perm RTree.keys pre
      refine ⟨l₁ ++ rest.keys ++ pre.flatMap RTree.keys, l₂, ?_, ?_⟩
      · simp only [RForest.keys]
        refine perm_of_count fun x => ?_
        have := h₁.count_eq x
        simp only [List.count_append] at this ⊢; omega
      · refine h₂.trans (subperm_of_count fun x => ?_)
        have c₂ := hrev.count_eq x
        simp only [RTree.keys, RForest.keys_of_ofTrees, List.flatMap_append, List.flatMap_cons,
          RForest.trees_keys, List.count_append] at c₂ ⊢
        omega
    · obtain ⟨l₁, l₂, h₁, h₂⟩ := RForest.keys_rerootIn_subperm b k rest H (t :: pre)
      refine ⟨l₁, l₂, List.Perm.trans (perm_of_count fun x => ?_) h₁, h₂⟩
      simp only [RForest.keys, List.flatMap_cons, List.count_append]; omega
end

/-! ## The normal form, without conditions on the keys -/

theorem RTree.crossOn_keys_sub (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    (∀ κ ∈ (RTree.crossOn key p inv c s).1.keys, κ = key ∨ κ ∈ c.keys ∨
        s.2 ≤ κ ∧ κ < (RTree.crossOn key p inv c s).2.1.2) ∧
      s.2 ≤ (RTree.crossOn key p inv c s).2.1.2 := by
  match c with
  | .equality .nil => simp [RTree.crossOn, RTree.keys, RForest.keys]
  | .crossing k₂ p₂ inv₂ c₂ =>
    simp only [RTree.crossOn, RTree.keys, List.mem_cons]
    refine ⟨fun κ hκ => ?_, by omega⟩
    rcases hκ with rfl | h
    · exact Or.inr (Or.inr ⟨le_refl _, by omega⟩)
    · exact Or.inr (Or.inl (Or.inr h))
  | .readout kr k z d => simp [RTree.crossOn, RTree.keys]
  | .equality (.cons t rest) =>
    simp only [RTree.crossOn, RTree.keys, List.mem_cons]
    exact ⟨fun κ hκ => by rcases hκ with h | h; exact Or.inl h; exact Or.inr (Or.inl h), le_refl _⟩
  | .corner c => simp [RTree.crossOn, RTree.keys]

mutual
/-- **The keys after the normal form**: keys of the tree, or fresh keys; the next fresh key grows. -/
theorem RTree.norm_keys_sub : ∀ (t : RTree) (s : WordProgram × ℕ),
    (∀ κ ∈ (t.norm s).1.keys, κ ∈ t.keys ∨ s.2 ≤ κ ∧ κ < (t.norm s).2.1.2) ∧ s.2 ≤ (t.norm s).2.1.2
  | .equality cs, s => by
    obtain ⟨h₂, h₃⟩ := RForest.norm_keys_sub cs s
    simp only [RTree.norm, RTree.collapse_keys, RTree.keys]
    exact ⟨h₂, h₃⟩
  | .crossing key p inv c, s => by
    obtain ⟨c₂, c₃⟩ := RTree.norm_keys_sub c s
    obtain ⟨o₂, o₃⟩ := RTree.crossOn_keys_sub key p inv (c.norm s).1 (c.norm s).2.1
    simp only [RTree.norm, RTree.keys, List.mem_cons]
    refine ⟨fun κ hκ => ?_, by omega⟩
    rcases o₂ κ hκ with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases c₂ κ h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨h'.1, by omega⟩
    · exact Or.inr ⟨by omega, h.2⟩
  | .readout _ _ _ _, s => ⟨fun κ hκ => Or.inl hκ, le_refl _⟩
  | .corner _, s => ⟨fun κ hκ => Or.inl hκ, le_refl _⟩

/-- The keys after the normal form of a forest. -/
theorem RForest.norm_keys_sub : ∀ (cs : RForest) (s : WordProgram × ℕ),
    (∀ κ ∈ (cs.norm s).1.flatMap RTree.keys, κ ∈ cs.keys ∨ s.2 ≤ κ ∧ κ < (cs.norm s).2.1.2) ∧
      s.2 ≤ (cs.norm s).2.1.2
  | .nil, s => by simp [RForest.norm]
  | .cons t rest, s => by
    obtain ⟨t₂, t₃⟩ := RTree.norm_keys_sub t s
    obtain ⟨r₂, r₃⟩ := RForest.norm_keys_sub rest (t.norm s).2.1
    simp only [RForest.norm, List.flatMap_append, RTree.spliceOne_keys, List.mem_append, RForest.keys]
    refine ⟨fun κ hκ => ?_, by omega⟩
    rcases hκ with h | h
    · rcases t₂ κ h with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr ⟨h'.1, by omega⟩
    · rcases r₂ κ h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨by omega, h'.2⟩
end

mutual
/-- **The steps of the normal form name keys of the tree or fresh keys**, with no condition on the keys. -/
theorem RTree.norm_touched' : ∀ (t : RTree) (s : WordProgram × ℕ),
    ∀ x ∈ (t.norm s).2.2, ∀ κ ∈ x.touched, κ ∈ t.keys ∨ s.2 ≤ κ
  | .equality cs, s => by simpa [RTree.norm, RTree.keys] using RForest.norm_touched' cs s
  | .crossing key p inv c, s => by
    intro x hx κ hκ
    simp only [RTree.norm, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases RTree.norm_touched' c s x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · exact Or.inr h
    · rcases RTree.crossOn_touched key p inv (c.norm s).1 (c.norm s).2.1 x hx κ hκ with h | h
      · exact Or.inl (by simp [RTree.keys, h])
      · rcases (RTree.norm_keys_sub c s).1 κ h with h' | h'
        · exact Or.inl (by simp [RTree.keys, h'])
        · exact Or.inr h'.1
  | .readout _ _ _ _, s => by simp [RTree.norm]
  | .corner _, s => by simp [RTree.norm]

/-- The steps of the normal form of a forest name keys of the forest or fresh keys. -/
theorem RForest.norm_touched' : ∀ (cs : RForest) (s : WordProgram × ℕ),
    ∀ x ∈ (cs.norm s).2.2, ∀ κ ∈ x.touched, κ ∈ cs.keys ∨ s.2 ≤ κ
  | .nil, s => by simp [RForest.norm]
  | .cons t rest, s => by
    intro x hx κ hκ
    simp only [RForest.norm, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases RTree.norm_touched' t s x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr h
    · rcases RForest.norm_touched' rest (t.norm s).2.1 x hx κ hκ with h | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr (by have := (RTree.norm_keys_sub t s).2; omega)
end

/-! ## Items name keys -/

mutual
/-- **The items of a tree name its keys.** -/
theorem RTree.ritems_key_mem : ∀ (t : RTree), ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.ritems_key_mem cs it h
  | .crossing key p _ c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.ritems_key_mem c it h]
    · simp [RTree.keys]
  | .readout key _ _ _, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

/-- The items of a forest name its keys. -/
theorem RForest.ritems_key_mem : ∀ (cs : RForest), ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.ritems_key_mem t it h]
    · simp [RForest.keys, RForest.ritems_key_mem rest it h]
end

end SymPlGH.Paper.Section14Record
