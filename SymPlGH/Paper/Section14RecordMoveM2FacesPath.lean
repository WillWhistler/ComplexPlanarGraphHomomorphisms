module

public import SymPlGH.Paper.Section14RecordMoveM2FacesMoved

/-!
# The items of a re-rooted tree (Lemma 14.8)

Re-rooting a tree of a record at a corner leaf (`RTree.rerootIn`) passes the crossings on the path from the root to
the leaf (`RTree.pathKeys`): each becomes the crossing under the key `b + key` with the inverse passage, its near side
the old far side. Every other item stays as it is. So every item of the tree, re-labelled (`relabel`), is an item of
the re-rooted tree (`RTree.ritems_rerootIn`), and the keys of the re-rooted tree are the keys off the path, the keys
`b + key` of the path and the keys of the attached tree (`RTree.keys_rerootIn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

mutual
/-- **The keys of the crossings on the path** from the root to the corner leaf `k`. -/
def RTree.pathKeys (k : ℕ) : RTree → List ℕ
  | .equality cs => cs.pathKeys k
  | .crossing key _ _ c => key :: c.pathKeys k
  | .readout _ _ _ _ => []
  | .corner _ => []

/-- The keys of the crossings on the path to the corner leaf `k` in the first tree of a forest that has it. -/
def RForest.pathKeys (k : ℕ) : RForest → List ℕ
  | .nil => []
  | .cons t rest => if k ∈ t.cornerNames then t.pathKeys k else rest.pathKeys k
end

/-- An item flipped onto the key `b + key`. -/
def RItem.flipTo (b : ℕ) (it : RItem) : RItem := ⟨b + it.key, it.side.map (!·), it.node⟩

mutual
theorem RTree.pathKeys_sub (k : ℕ) : ∀ t : RTree, ∀ κ ∈ t.pathKeys k, κ ∈ t.keys
  | .equality cs, κ, h => RForest.pathKeys_sub k cs κ h
  | .crossing key _ _ c, κ, h => by
    simp only [RTree.pathKeys, List.mem_cons] at h
    rcases h with rfl | h
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.pathKeys_sub k c κ h]
  | .readout _ _ _ _, κ, h => by simp [RTree.pathKeys] at h
  | .corner _, κ, h => by simp [RTree.pathKeys] at h

theorem RForest.pathKeys_sub (k : ℕ) : ∀ cs : RForest, ∀ κ ∈ cs.pathKeys k, κ ∈ cs.keys
  | .nil, κ, h => by simp [RForest.pathKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.pathKeys] at h
    split_ifs at h
    · simp [RForest.keys, RTree.pathKeys_sub k t κ h]
    · simp [RForest.keys, RForest.pathKeys_sub k rest κ h]
end

mutual
theorem RTree.key_mem_of_ritems_path : ∀ t : RTree, ∀ it ∈ t.ritems, it.key ∈ t.keys
  | .equality cs, it, h => RForest.key_mem_of_ritems_path cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with rfl | h | rfl
    · simp [RTree.keys]
    · simp [RTree.keys, RTree.key_mem_of_ritems_path c it h]
    · simp [RTree.keys]
  | .readout key k p d, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.keys]
  | .corner _, it, h => by simp [RTree.ritems] at h

theorem RForest.key_mem_of_ritems_path : ∀ cs : RForest, ∀ it ∈ cs.ritems, it.key ∈ cs.keys
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · simp [RForest.keys, RTree.key_mem_of_ritems_path t it h]
    · simp [RForest.keys, RForest.key_mem_of_ritems_path rest it h]
end

theorem RForest.ritems_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.ritems, RForest.ritems_ofTrees ts]

theorem RForest.keys_ofTrees' : ∀ ts : List RTree, (RForest.ofTrees ts).keys = ts.flatMap RTree.keys
  | [] => rfl
  | t :: ts => by simp [RForest.ofTrees, RForest.keys, RForest.keys_ofTrees' ts]

theorem RForest.ritems_trees : ∀ cs : RForest, cs.trees.flatMap RTree.ritems = cs.ritems
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.ritems, ← RForest.ritems_trees rest]

theorem RForest.keys_trees : ∀ cs : RForest, cs.trees.flatMap RTree.keys = cs.keys
  | .nil => rfl
  | .cons t rest => by simp [RForest.trees, RForest.keys, ← RForest.keys_trees rest]

mutual
/-- **The items of a re-rooted tree**: an item of a crossing on the path, flipped onto `b + key`, an item off the
path as it is, and every item of the attached tree. -/
theorem RTree.ritems_rerootIn (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → t.keys.Nodup →
    (∀ it ∈ t.ritems, (it.key ∈ t.pathKeys k → it.flipTo b ∈ (t.rerootIn b k H).ritems) ∧
      (it.key ∉ t.pathKeys k → it ∈ (t.rerootIn b k H).ritems)) ∧
    (∀ it ∈ H.ritems, it ∈ (t.rerootIn b k H).ritems)
  | .equality cs, H, hk, hn => by
    have := RForest.ritems_rerootIn b k cs H [] (by simpa [RTree.cornerNames] using hk) (by simpa [RTree.keys] using hn)
    simp only [RTree.rerootIn, RTree.ritems, RTree.pathKeys]
    exact ⟨this.1, this.2.1⟩
  | .crossing key p inv c, H, hk, hn => by
    simp only [RTree.keys, List.nodup_cons] at hn
    have ih := RTree.ritems_rerootIn b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk) hn.2
    simp only [RTree.rerootIn, RTree.ritems, RTree.pathKeys]
    refine ⟨fun it hit => ?_, fun it hit => ih.2 it (by simp [RTree.ritems, hit])⟩
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | hit | rfl
    · refine ⟨fun _ => ih.2 _ ?_, fun h => absurd List.mem_cons_self h⟩
      simp [RTree.ritems, RItem.flipTo]
    · have hne : it.key ≠ key := fun e => hn.1 (e ▸ RTree.key_mem_of_ritems_path c it hit)
      obtain ⟨h₁, h₂⟩ := ih.1 it hit
      refine ⟨fun h => h₁ ?_, fun h => h₂ fun h' => h (List.mem_cons_of_mem _ h')⟩
      rcases List.mem_cons.mp h with h | h
      · exact absurd h hne
      · exact h
    · refine ⟨fun _ => ih.2 _ ?_, fun h => absurd List.mem_cons_self h⟩
      simp [RTree.ritems, RItem.flipTo]
  | .readout _ _ _ _, H, hk, _ => by simp [RTree.cornerNames] at hk
  | .corner _, H, _, _ => by simp [RTree.rerootIn, RTree.ritems]

/-- The items of a forest re-rooted at a leaf of it, the trees `pre` before it already passed. -/
theorem RForest.ritems_rerootIn (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    cs.keys.Nodup →
    (∀ it ∈ cs.ritems, (it.key ∈ cs.pathKeys k → it.flipTo b ∈ (RForest.rerootIn b k cs H pre).ritems) ∧
      (it.key ∉ cs.pathKeys k → it ∈ (RForest.rerootIn b k cs H pre).ritems)) ∧
    (∀ it ∈ H.ritems, it ∈ (RForest.rerootIn b k cs H pre).ritems) ∧
    (∀ u ∈ pre, ∀ it ∈ u.ritems, it ∈ (RForest.rerootIn b k cs H pre).ritems)
  | .nil, _, _, hk, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, hn => by
    simp only [RForest.keys] at hn
    have hdis := (List.nodup_append.mp hn).2.2
    simp only [RForest.rerootIn, RForest.pathKeys, RForest.ritems]
    split_ifs with hkt
    · have ih := RTree.ritems_rerootIn b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt (List.nodup_append.mp hn).1
      have hH : ∀ it ∈ (RTree.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))).ritems,
          it ∈ (t.rerootIn b k (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse)))).ritems := ih.2
      simp only [RTree.ritems, RForest.ritems_ofTrees, List.flatMap_append, List.flatMap_cons,
        List.mem_append, List.mem_flatMap, List.mem_reverse] at hH
      refine ⟨fun it hit => ?_, fun it hit => hH it (Or.inr (Or.inl hit)),
        fun u hu it hit => hH it (Or.inr (Or.inr ⟨u, hu, hit⟩))⟩
      rcases List.mem_append.mp hit with hit | hit
      · exact ih.1 it hit
      · have hit' : ∃ a ∈ rest.trees, it ∈ a.ritems := by
          rw [← RForest.ritems_trees rest] at hit
          exact List.mem_flatMap.mp hit
        refine ⟨fun h => ?_, fun _ => hH it (Or.inl hit')⟩
        exact absurd rfl (hdis _ (RTree.pathKeys_sub k t _ h) _ (RForest.key_mem_of_ritems_path rest it hit))
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      have ih := RForest.ritems_rerootIn b k rest H (t :: pre) hkr (List.nodup_append.mp hn).2.1
      refine ⟨fun it hit => ?_, ih.2.1, fun u hu => ih.2.2 u (List.mem_cons_of_mem _ hu)⟩
      rcases List.mem_append.mp hit with hit | hit
      · refine ⟨fun h => ?_, fun _ => ih.2.2 t List.mem_cons_self it hit⟩
        exact absurd rfl (hdis _ (RTree.key_mem_of_ritems_path t it hit) _ (RForest.pathKeys_sub k rest _ h))
      · exact ih.1 it hit
end

mutual
/-- **The keys of a re-rooted tree**: those of the attached tree, the keys `b + key` of the path, and keys of the
tree. -/
theorem RTree.keys_rerootIn_mem (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames → ∀ κ ∈ (t.rerootIn b k H).keys,
    κ ∈ H.keys ∨ (∃ κ' ∈ t.pathKeys k, κ = b + κ') ∨ κ ∈ t.keys
  | .equality cs, H, hk, κ, h => by
    rcases RForest.keys_rerootIn_mem b k cs H [] (by simpa [RTree.cornerNames] using hk) κ
      (by simpa [RTree.rerootIn] using h) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by simpa [RTree.pathKeys] using h))
    · exact Or.inr (Or.inr (by simpa [RTree.keys] using h))
    · simp at h
  | .crossing key p inv c, H, hk, κ, h => by
    rcases RTree.keys_rerootIn_mem b k c (.crossing (b + key) p (!inv) H) (by simpa [RTree.cornerNames] using hk) κ
      (by simpa [RTree.rerootIn] using h) with h | ⟨κ', hκ', rfl⟩ | h
    · simp only [RTree.keys, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (Or.inl ⟨key, by simp [RTree.pathKeys], rfl⟩)
      · exact Or.inl h
    · exact Or.inr (Or.inl ⟨κ', by simp [RTree.pathKeys, hκ'], rfl⟩)
    · exact Or.inr (Or.inr (by simp [RTree.keys, h]))
  | .readout _ _ _ _, H, hk, _, _ => by simp [RTree.cornerNames] at hk
  | .corner _, H, _, κ, h => Or.inl (by simpa [RTree.rerootIn] using h)

/-- The keys of a re-rooted forest, the trees `pre` before it already passed. -/
theorem RForest.keys_rerootIn_mem (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    ∀ κ ∈ (RForest.rerootIn b k cs H pre).keys,
      κ ∈ H.keys ∨ (∃ κ' ∈ cs.pathKeys k, κ = b + κ') ∨ κ ∈ cs.keys ∨ κ ∈ pre.flatMap RTree.keys
  | .nil, _, _, hk, _, _ => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk, κ, h => by
    simp only [RForest.rerootIn] at h
    split_ifs at h with hkt
    · rcases RTree.keys_rerootIn_mem b k t _ hkt κ h with h | h | h
      · simp only [RTree.keys, RForest.keys_ofTrees', List.flatMap_append, List.flatMap_cons, List.mem_append,
          ← RForest.keys_trees rest] at h
        rcases h with h | h | h
        · rw [RForest.keys_trees rest] at h
          exact Or.inr (Or.inr (Or.inl (by simp [RForest.keys, h])))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
      · exact Or.inr (Or.inl (by simpa [RForest.pathKeys, hkt] using h))
      · exact Or.inr (Or.inr (Or.inl (by simp [RForest.keys, h])))
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      rcases RForest.keys_rerootIn_mem b k rest H (t :: pre) hkr κ h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by simpa [RForest.pathKeys, hkt] using h))
      · exact Or.inr (Or.inr (Or.inl (by simp [RForest.keys, h])))
      · simp only [List.flatMap_cons, List.mem_append] at h
        rcases h with h | h
        · exact Or.inr (Or.inr (Or.inl (by simp [RForest.keys, h])))
        · exact Or.inr (Or.inr (Or.inr h))
end

mutual
/-- **The keys of the attached tree and the moved keys of the path are keys of the re-rooted tree.** -/
theorem RTree.keys_rerootIn_sup (b k : ℕ) : ∀ (t H : RTree), k ∈ t.cornerNames →
    (∀ κ ∈ H.keys, κ ∈ (t.rerootIn b k H).keys) ∧ ∀ κ ∈ t.pathKeys k, b + κ ∈ (t.rerootIn b k H).keys
  | .equality cs, H, hk => by
    have := RForest.keys_rerootIn_sup b k cs H [] (by simpa [RTree.cornerNames] using hk)
    simpa [RTree.rerootIn, RTree.pathKeys] using this
  | .crossing key p inv c, H, hk => by
    obtain ⟨h₁, h₂⟩ := RTree.keys_rerootIn_sup b k c (.crossing (b + key) p (!inv) H)
      (by simpa [RTree.cornerNames] using hk)
    refine ⟨fun κ hκ => h₁ κ (by simp [RTree.keys, hκ]), fun κ hκ => ?_⟩
    simp only [RTree.pathKeys, List.mem_cons] at hκ
    rcases hκ with rfl | hκ
    · exact h₁ _ (by simp [RTree.keys])
    · exact h₂ κ hκ
  | .readout _ _ _ _, H, hk => by simp [RTree.cornerNames] at hk
  | .corner _, H, _ => ⟨fun κ hκ => by simpa [RTree.rerootIn] using hκ, fun κ hκ => by simp [RTree.pathKeys] at hκ⟩

/-- The keys of the attached tree and the moved keys of the path in a re-rooted forest. -/
theorem RForest.keys_rerootIn_sup (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree), k ∈ cs.cornerNames →
    (∀ κ ∈ H.keys, κ ∈ (RForest.rerootIn b k cs H pre).keys) ∧
      ∀ κ ∈ cs.pathKeys k, b + κ ∈ (RForest.rerootIn b k cs H pre).keys
  | .nil, _, _, hk => by simp [RForest.cornerNames] at hk
  | .cons t rest, H, pre, hk => by
    simp only [RForest.rerootIn, RForest.pathKeys]
    split_ifs with hkt
    · obtain ⟨h₁, h₂⟩ := RTree.keys_rerootIn_sup b k t
        (.equality (RForest.ofTrees (rest.trees ++ H :: pre.reverse))) hkt
      refine ⟨fun κ hκ => h₁ κ ?_, h₂⟩
      simp [RTree.keys, RForest.keys_ofTrees', hκ]
    · have hkr : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at hk
        exact hk.resolve_left hkt
      exact RForest.keys_rerootIn_sup b k rest H (t :: pre) hkr
end

/-- **Every item of a tree, re-labelled, is an item of the tree re-rooted at a corner leaf**, the old root attached
as a corner leaf, when the further keys `N'` name no moved key. -/
theorem relabel_mem_rerootIn (b k k₀ : ℕ) (t : RTree) (hk : k ∈ t.cornerNames) (hnd : t.keys.Nodup)
    (hb : ∀ κ ∈ t.keys, κ < b) (N' : List ℕ) (hN : ∀ κ ∈ t.keys, b + κ ∉ N') :
    ∀ it ∈ t.ritems, relabel b ((t.rerootIn b k (.corner k₀)).keys ++ N') it ∈ (t.rerootIn b k (.corner k₀)).ritems := by
  intro it hit
  have hkey := RTree.key_mem_of_ritems_path t it hit
  obtain ⟨h₁, h₂⟩ := (RTree.ritems_rerootIn b k t (.corner k₀) hk hnd).1 it hit
  by_cases hp : it.key ∈ t.pathKeys k
  · have hin : b + it.key ∈ (t.rerootIn b k (.corner k₀)).keys ++ N' :=
      List.mem_append_left _ ((RTree.keys_rerootIn_sup b k t (.corner k₀) hk).2 _ hp)
    unfold relabel
    rw [if_pos hin]
    exact h₁ hp
  · have hout : b + it.key ∉ (t.rerootIn b k (.corner k₀)).keys ++ N' := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases RTree.keys_rerootIn_mem b k t (.corner k₀) hk _ hm with h | ⟨κ', hκ', he⟩ | h
        · simp [RTree.keys] at h
        · have : it.key = κ' := by omega
          exact hp (this ▸ hκ')
        · have := hb _ h; omega
      · exact hN _ hkey hm
    unfold relabel
    rw [if_neg hout]
    exact h₂ hp

/-- Items of a tree that is not re-rooted are not re-labelled. -/
theorem relabel_of_keys (b : ℕ) (t : RTree) (hb : ∀ κ ∈ t.keys, κ < b) (N' : List ℕ)
    (hN : ∀ κ ∈ t.keys, b + κ ∉ N') : ∀ it ∈ t.ritems, relabel b (t.keys ++ N') it = it := by
  intro it hit
  have hkey := RTree.key_mem_of_ritems_path t it hit
  unfold relabel
  rw [if_neg]
  intro hm
  rcases List.mem_append.mp hm with hm | hm
  · have := hb _ hm; omega
  · exact hN _ hkey hm

end SymPlGH.Paper.Section14Record
