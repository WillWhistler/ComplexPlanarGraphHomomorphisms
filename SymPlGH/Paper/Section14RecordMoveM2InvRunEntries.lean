module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunTrees
public import SymPlGH.Paper.Section14RecordMoveM2InvKeysSub

/-!
# The items of the stretches and of the moved interval are left alone (proof of Lemma 14.23)

The keys of the trees of a record are distinct, so the items of the stretches and of the moved interval name keys
that are no keys of the trees of the two neighbours (`keys_treeAt_stretch`, `keys_treeAt_apart`). Such items are left
alone by the re-labelling of the re-rooted trees and by the steps of the normal form (`m2_untouched_stretch`,
`m2_untouched_moved`).

The fact used: the trees at `z`, `ra` and `R (L z)` are distinct entries (`hdist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## Distinct keys -/

theorem pairwise_ne_or {α : Type} {R : α → α → Prop} : ∀ {l : List α}, l.Pairwise R →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b ∨ R b a
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb, hab => by
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact Or.inl (h.1 b hb)
    · exact Or.inr (h.1 a ha)
    · exact pairwise_ne_or h.2 a ha b hb hab

/-- **Keys of the vertex trees and of the hanging trees are apart.** -/
theorem keys_vertex_stretch (hI : RunInvCore K r) {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) {t : RTree}
    (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) {κ : ℕ} (h₁ : κ ∈ v.2.keys) (h₂ : κ ∈ t.keys) : False := by
  have hn := hI.keysNodup
  simp only [Record.rtrees, List.flatMap_append, List.nodup_append] at hn
  exact hn.2.2 κ (List.mem_flatMap.mpr ⟨v.2, List.mem_map_of_mem hv, h₁⟩) κ
    (List.mem_flatMap.mpr ⟨t, ht, h₂⟩) rfl

/-- **Keys of two distinct vertex trees are apart.** -/
theorem keys_vertex_vertex (hI : RunInvCore K r) {v w : ℕ × RTree} (hv : v ∈ r.vertexTrees) (hw : w ∈ r.vertexTrees)
    (hvw : v ≠ w) {κ : ℕ} (h₁ : κ ∈ v.2.keys) (h₂ : κ ∈ w.2.keys) : False := by
  have hn := hI.keysNodup
  simp only [Record.rtrees, List.flatMap_append, List.nodup_append] at hn
  have h1 := hn.1
  rw [List.flatMap_map, List.nodup_flatMap] at h1
  rcases pairwise_ne_or h1.2 v hv w hw hvw with h | h
  · exact h h₁ h₂
  · exact h h₂ h₁

theorem treeAt_mem_of_key {j κ : ℕ} (hj : κ ∈ (r.treeAt j).2.keys) : r.treeAt j ∈ r.vertexTrees := by
  unfold Record.treeAt at hj ⊢
  cases hf : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with
  | none => simp [hf, RTree.keys, RForest.keys] at hj
  | some v => simp only [Option.getD_some]; exact List.mem_of_find?_eq_some hf

/-- The trees at two darts with distinct tree entries have apart keys. -/
theorem keys_treeAt_apart (hI : RunInvCore K r) {j₁ j₂ : ℕ} (hne : r.treeAt j₁ ≠ r.treeAt j₂) {κ : ℕ}
    (h₁ : κ ∈ (r.treeAt j₁).2.keys) (h₂ : κ ∈ (r.treeAt j₂).2.keys) : False :=
  keys_vertex_vertex hI (treeAt_mem_of_key h₁) (treeAt_mem_of_key h₂) hne h₁ h₂

/-- The keys of the tree at a dart and of a hanging tree are apart. -/
theorem keys_treeAt_stretch (hI : RunInvCore K r) (j : ℕ) {t : RTree}
    (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) {κ : ℕ}
    (h₁ : κ ∈ (r.treeAt j).2.keys) (h₂ : κ ∈ t.keys) : False :=
  keys_vertex_stretch hI (treeAt_mem_of_key h₁) ht h₁ h₂

/-- The keys of the tree at a dart lie below the bound. -/
theorem treeAt_keys_lt {j κ : ℕ} (hj : κ ∈ (r.treeAt j).2.keys) : κ < r.keyBound := by
  refine lt_keyBound_of_tree r ?_ hj
  simp only [Record.trees, List.mem_append, List.mem_map]
  exact Or.inl ⟨_, treeAt_mem_of_key hj, rfl⟩

theorem stretchOf_mem (i : ℕ) {t : Bool × RTree} (ht : t ∈ r.stretchOf i) :
    t.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := by
  unfold Record.stretchOf at ht
  cases hl : r.stretches.lookup i with
  | none => simp [hl] at ht
  | some l =>
    simp only [hl, Option.getD_some] at ht
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
    exact List.mem_flatMap.mpr ⟨(i, l), by rw [e]; simp, List.mem_map_of_mem ht⟩

/-- The keys of a re-rooted tree: keys of the tree, or `B` plus keys of the tree. -/
theorem rerootAt_keys_sub (B j : ℕ) : ∀ κ ∈ (r.rerootAt B j).keys,
    κ ∈ (r.treeAt j).2.keys ∨ ∃ κ' ∈ (r.treeAt j).2.keys, κ = B + κ' := by
  intro κ hκ
  unfold Record.rerootAt at hκ
  split at hκ
  · exact Or.inl hκ
  · rcases RTree.keys_rerootIn_sub _ _ _ _ κ hκ with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · simp [RTree.keys] at h

/-- **A key apart from the trees of the two neighbours is left alone**: the re-labelling keeps its items, and the
steps of the normal form do not name it. -/
theorem m2_untouched {κ : ℕ} (hlt : κ < r.keyBound) (h₁ : κ ∉ (r.treeAt (r.m2Ra d)).2.keys)
    (h₂ : κ ∉ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.keys) :
    (∀ it : RItem, it.key = κ → relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) it = it) ∧
      ∀ x ∈ r.m2St d, κ ∉ x.touched := by
  have hx : ∀ j, κ ∉ (r.treeAt j).2.keys → κ ∉ (r.rerootAt r.keyBound j).keys ∧
      r.keyBound + κ ∉ (r.rerootAt r.keyBound j).keys := by
    intro j hj
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases rerootAt_keys_sub r.keyBound j κ h with h' | ⟨κ', h', e⟩
      · exact hj h'
      · omega
    · rcases rerootAt_keys_sub r.keyBound j _ h with h' | ⟨κ', h', e⟩
      · have := treeAt_keys_lt h'; omega
      · have : κ = κ' := by omega
        exact hj (this ▸ h')
  obtain ⟨a₁, a₂⟩ := hx _ h₁
  obtain ⟨b₁, b₂⟩ := hx _ h₂
  refine ⟨fun it hk => ?_, fun x hxs hκ => ?_⟩
  · unfold relabel
    rw [if_neg]
    rw [hk, List.mem_append]
    rintro (h | h)
    · exact a₂ h
    · exact b₂ h
  · have hstep : ∀ y ∈ (r.m2Nf d).2.2, κ ∉ y.touched := by
      intro y hy hκy
      unfold Record.m2Nf at hy
      rcases RTree.norm_touched' _ _ y hy κ hκy with h | h
      · unfold m2Merge at h
        split at h
        · simp only [RTree.keys, RForest.keys, List.mem_append, List.not_mem_nil, or_false] at h
          rcases h with h | h
          · exact a₁ h
          · exact b₁ h
        · simp only [m2Raw, RTree.keys, RForest.keys, List.mem_cons, List.mem_append, List.not_mem_nil,
            or_false] at h
          rcases h with (h | h) | h
          · omega
          · exact a₁ h
          · exact b₁ h
      · simp only at h; omega
    unfold Record.m2St m2Steps at hxs
    split at hxs
    · rcases List.mem_cons.mp hxs with rfl | hxs
      · simp only [NormStep.touched, List.mem_singleton] at hκ; omega
      · exact hstep x hxs hκ
    · exact hstep x hxs hκ

/-- The trees of the moved interval are hanging trees of the record, or the tree at `z`. -/
theorem m2Fz_cases {t : Bool × RTree} (ht : t ∈ r.m2Fz d) :
    t.2 ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd) ∨ t.2 = (r.treeAt (r.m2z d)).2 := by
  rcases mem_m2Fz ht with ht | ⟨ht, -⟩ | ht
  · exact Or.inl (stretchOf_mem _ ht)
  · exact Or.inr ht
  · exact Or.inl (stretchOf_mem _ ht)

/-- **The items of the stretches are left alone.** -/
theorem m2_untouched_stretch (hI : RunInvCore K r) (j : ℕ) : ∀ it ∈ r.stretchItems j,
    relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) it = it ∧ ∀ x ∈ r.m2St d, it.key ∉ x.touched := by
  intro it hit
  unfold Record.stretchItems at hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  have hts : t.2 ∈ r.stretches.flatMap fun s => s.2.map Prod.snd := stretchOf_mem j ht
  have hk := RTree.ritems_key_mem t.2 it hit
  have hlt : it.key < r.keyBound := lt_keyBound_of_tree r (by
    simp only [Record.trees, List.mem_append]; exact Or.inr hts) hk
  obtain ⟨u₁, u₂⟩ := m2_untouched (d := d) hlt (fun h => keys_treeAt_stretch hI _ hts h hk)
    (fun h => keys_treeAt_stretch hI _ hts h hk)
  exact ⟨u₁ it rfl, u₂⟩

/-- **The items of the moved interval are left alone.** -/
theorem m2_untouched_moved (hI : RunInvCore K r)
    (hdist : r.treeAt (r.m2z d) ≠ r.treeAt (r.m2Ra d) ∧
      r.treeAt (r.m2z d) ≠ r.treeAt (r.graph.R (r.graph.L (r.m2z d)))) : ∀ it ∈ intervalItems (r.m2Fz d),
    relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys) it = it ∧ ∀ x ∈ r.m2St d, it.key ∉ x.touched := by
  intro it hit
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp hit
  have hk := RTree.ritems_key_mem t.2 it hit
  rcases m2Fz_cases ht with hts | hz
  · have hlt : it.key < r.keyBound := lt_keyBound_of_tree r (by
      simp only [Record.trees, List.mem_append]; exact Or.inr hts) hk
    obtain ⟨u₁, u₂⟩ := m2_untouched (d := d) hlt (fun h => keys_treeAt_stretch hI _ hts h hk)
      (fun h => keys_treeAt_stretch hI _ hts h hk)
    exact ⟨u₁ it rfl, u₂⟩
  · rw [hz] at hk
    obtain ⟨u₁, u₂⟩ := m2_untouched (d := d) (treeAt_keys_lt hk) (fun h => keys_treeAt_apart hI hdist.1 hk h)
      (fun h => keys_treeAt_apart hI hdist.2 hk h)
    exact ⟨u₁ it rfl, u₂⟩

end SymPlGH.Paper.Section14Record
