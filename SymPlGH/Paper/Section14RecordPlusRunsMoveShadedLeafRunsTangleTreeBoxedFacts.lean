module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxedRuns

/-!
# A tree of a record put into a box: the readings and the nodes of the items (Lemma 14.39(d))

For a tree `t` of a record `r` with distinct keys over its trees, whose readings read sides of crossings and readout
leaves of its trees:

* the readings read the items of `t` as items of `t` (`Record.treeBoxed_read`);
* the boxed record has the nodes of the items of `r` (`Record.treeBoxed_itemNodes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

namespace Record

variable {r : Record} {i root : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}

theorem own_cross (hi : r.vertexTrees[i]? = some (root, t)) (hkeys : (r.trees.flatMap RTree.keys).Nodup) {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems r) (hκ : κ ∈ t.keys) : (κ, p) ∈ t.crossingsKN := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, -⟩ := treeBoxed_trees (kf := id) (c := 0) hl hA
  unfold Record.crossingItems at h
  obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp h
  rw [hT] at hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb | rfl | hb | hb
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_left _ hb) hκ (RTree.crossKey_mem b _ hbx)).elim
  · exact hbx
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_right _ (List.mem_append_left _ hb)) hκ
      (RTree.crossKey_mem b _ hbx)).elim
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_right _ (List.mem_append_right _ hb)) hκ
      (RTree.crossKey_mem b _ hbx)).elim

theorem own_read (hi : r.vertexTrees[i]? = some (root, t)) (hkeys : (r.trees.flatMap RTree.keys).Nodup) {κ p d : ℕ}
    (h : (κ, p, d) ∈ Record.readoutItems r) (hκ : κ ∈ t.keys) : (κ, p, d) ∈ t.readoutsKND := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, -⟩ := treeBoxed_trees (kf := id) (c := 0) hl hA
  unfold Record.readoutItems at h
  obtain ⟨b, hb, hbx⟩ := List.mem_flatMap.mp h
  rw [hT] at hb
  simp only [List.mem_append, List.mem_cons] at hb
  rcases hb with hb | rfl | hb | hb
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_left _ hb) hκ (RTree.readKey_mem b _ hbx)).elim
  · exact hbx
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_right _ (List.mem_append_left _ hb)) hκ
      (RTree.readKey_mem b _ hbx)).elim
  · exact (flatMap_nodup_disj hkeys hT (List.mem_append_right _ (List.mem_append_right _ hb)) hκ
      (RTree.readKey_mem b _ hbx)).elim

/-- **The readings read the items of `t` as items of `t`.** -/
theorem treeBoxed_read (hi : r.vertexTrees[i]? = some (root, t)) (hkeys : (r.trees.flatMap RTree.keys).Nodup)
    (hitems : ∀ f, f < r.faces.length → ∀ it ∈ Record.faceReading (r.faces.getD f ([], [], 0)),
      (∃ b, it.side = some b ∧ ∃ p, (it.key, p) ∈ Record.crossingItems r) ∨
        (it.side = none ∧ ∃ p d, (it.key, p, d) ∈ Record.readoutItems r))
    (f : ℕ) (hf : f < r.faces.length) (it : RItem) (hit : it ∈ Record.faceReading (r.faces.getD f ([], [], 0)))
    (hκ : it.key ∈ t.keys) : ∃ it' ∈ t.ritems, it'.key = it.key ∧ it'.sideCode = it.sideCode := by
  rcases hitems f hf it hit with ⟨b, hb, p, hp⟩ | ⟨hb, p, d, hp⟩
  · obtain ⟨h0, h1⟩ := (RTree.items_of_kn t).1 _ _ (own_cross hi hkeys hp hκ)
    cases b
    · exact ⟨_, h0, rfl, by simp [RItem.sideCode, hb]⟩
    · exact ⟨_, h1, rfl, by simp [RItem.sideCode, hb]⟩
  · exact ⟨_, (RTree.items_of_kn t).2 _ _ _ (own_read hi hkeys hp hκ), rfl,
      by simp [RItem.sideCode, hb]⟩

theorem treeBoxed_allItems_nodes : (r.treeBoxed i t kf c).allItems.map RItem.node =
    r.allItems.map RItem.node ++ (List.range t.ritems.length).reverse.map fun j => (tItem t j).node := by
  have hn : RItem.node ∘ boxNear t kf = RItem.node := by
    funext it; unfold boxNear; simp only [Function.comp_apply]; split <;> rfl
  simp only [Record.allItems, Record.treeBoxed, List.flatMap_append, List.flatMap_map, List.map_append,
    List.map_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_cons, List.flatten_nil]
  congr 1
  · refine List.flatMap_congr fun F _ => ?_
    rw [← List.map_flatten, List.map_map, hn]
  · simp

/-- The crossings of the boxed record: those of `r`, and the fresh ones by the nodes of the items. -/
theorem treeBoxed_cross (hi : r.vertexTrees[i]? = some (root, t)) {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems (r.treeBoxed i t kf c)) :
    (κ, p) ∈ Record.crossingItems r ∨ ∃ j, j < t.ritems.length ∧ p = (tItem t j).node := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  unfold Record.crossingItems at h ⊢
  rw [hT'] at h; rw [hT]
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at h ⊢
  obtain ⟨b, hb, hbx⟩ := h
  rcases hb with hb | rfl | hb | hb | hb
  · exact .inl ⟨b, .inl hb, hbx⟩
  · simp [RTree.crossingsKN, RForest.crossingsKN] at hbx
  · exact .inl ⟨b, .inr (.inr (.inl hb)), hbx⟩
  · obtain ⟨j, hj, -, rfl⟩ := (freshTrees_crossings (r := r) (t := t) (kf := kf) t.ritems.length κ p).mp
      (List.mem_flatMap.mpr ⟨b, hb, hbx⟩)
    exact .inr ⟨j, hj, rfl⟩
  · exact .inl ⟨b, .inr (.inr (.inr hb)), hbx⟩

theorem treeBoxed_cross_old (hi : r.vertexTrees[i]? = some (root, t)) {κ p : ℕ}
    (h : (κ, p) ∈ Record.crossingItems r) (hκ : κ ∉ t.keys) :
    (κ, p) ∈ Record.crossingItems (r.treeBoxed i t kf c) := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  unfold Record.crossingItems at h ⊢
  rw [hT] at h; rw [hT']
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at h ⊢
  obtain ⟨b, hb, hbx⟩ := h
  rcases hb with hb | rfl | hb | hb
  · exact ⟨b, .inl hb, hbx⟩
  · exact absurd (RTree.crossKey_mem b _ hbx) hκ
  · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
  · exact ⟨b, .inr (.inr (.inr (.inr hb))), hbx⟩

theorem treeBoxed_read_items (hi : r.vertexTrees[i]? = some (root, t)) {κ p d : ℕ}
    (h : (κ, p, d) ∈ Record.readoutItems (r.treeBoxed i t kf c)) : (κ, p, d) ∈ Record.readoutItems r := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  have hF := freshTrees_readouts (r := r) (t := t) (kf := kf) t.ritems.length (κ, p, d)
  unfold Record.readoutItems at h ⊢
  rw [hT'] at h; rw [hT]
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at h hF ⊢
  obtain ⟨b, hb, hbx⟩ := h
  rcases hb with hb | rfl | hb | hb | hb
  · exact ⟨b, .inl hb, hbx⟩
  · simp [RTree.readoutsKND, RForest.readoutsKND] at hbx
  · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
  · exact absurd ⟨b, hb, hbx⟩ hF
  · exact ⟨b, .inr (.inr (.inr hb)), hbx⟩

theorem treeBoxed_read_old (hi : r.vertexTrees[i]? = some (root, t)) {κ p d : ℕ}
    (h : (κ, p, d) ∈ Record.readoutItems r) (hκ : κ ∉ t.keys) :
    (κ, p, d) ∈ Record.readoutItems (r.treeBoxed i t kf c) := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, hT'⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  unfold Record.readoutItems at h ⊢
  rw [hT] at h; rw [hT']
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons] at h ⊢
  obtain ⟨b, hb, hbx⟩ := h
  rcases hb with hb | rfl | hb | hb
  · exact ⟨b, .inl hb, hbx⟩
  · exact absurd (RTree.readKey_mem b _ hbx) hκ
  · exact ⟨b, .inr (.inr (.inl hb)), hbx⟩
  · exact ⟨b, .inr (.inr (.inr (.inr hb))), hbx⟩

/-- **The boxed record has the nodes of the items of `r`.** -/
theorem treeBoxed_itemNodes (hi : r.vertexTrees[i]? = some (root, t)) (hkeys : (r.trees.flatMap RTree.keys).Nodup)
    (p : ℕ) : p ∈ Record.itemNodes (r.treeBoxed i t kf c) ↔ p ∈ Record.itemNodes r := by
  obtain ⟨A, B, hl, hA⟩ := list_split_at hi
  obtain ⟨hT, -⟩ := treeBoxed_trees (kf := kf) (c := c) hl hA
  have hmemT : t ∈ r.trees := by rw [hT]; simp
  have hC : ∀ κ p, (κ, p) ∈ Record.crossingItems r → p ∈ Record.itemNodes r := fun κ p h =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, h, rfl⟩))
  have hR : ∀ κ p d, (κ, p, d) ∈ Record.readoutItems r → p ∈ Record.itemNodes r := fun κ p d h =>
    List.mem_append_right _ (List.mem_map.mpr ⟨(κ, p, d), h, rfl⟩)
  have htn : ∀ j, j < t.ritems.length → (tItem t j).node ∈ Record.itemNodes r := by
    intro j hj
    obtain ⟨h1, h2⟩ := RTree.ritems_itemKN t _ (tItem_mem hj)
    cases hs : (tItem t j).side with
    | some b => exact hC _ _ (List.mem_flatMap.mpr ⟨t, hmemT, h1 b hs⟩)
    | none =>
      obtain ⟨e, he⟩ := h2 hs
      exact hR _ _ _ (List.mem_flatMap.mpr ⟨t, hmemT, he⟩)
  have hbox : ∀ j, j < t.ritems.length → (tItem t j).node ∈ Record.itemNodes (r.treeBoxed i t kf c) := by
    intro j hj
    unfold Record.itemNodes
    rw [treeBoxed_allItems_nodes]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨j, by simp [hj], rfl⟩)))
  have hitem : ∀ it ∈ t.ritems, ∃ j, j < t.ritems.length ∧ (tItem t j).node = it.node := fun it hit => by
    obtain ⟨j, hj, he⟩ := idx_of_mem hit
    exact ⟨j, hj, by rw [he]⟩
  constructor
  · intro h
    unfold Record.itemNodes at h
    rw [treeBoxed_allItems_nodes] at h
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_range] at h
    rcases h with ((⟨it, hit, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
    · exact htn j hj
    · rcases treeBoxed_cross hi hx with h | ⟨j, hj, he⟩
      · exact hC _ _ h
      · rw [he]; exact htn j hj
    · exact hR _ _ _ (treeBoxed_read_items hi hx)
  · intro h
    unfold Record.itemNodes at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨it, hit, rfl⟩ | ⟨⟨κ, q⟩, hx, rfl⟩) | ⟨⟨κ, q, d⟩, hx, rfl⟩
    · unfold Record.itemNodes; rw [treeBoxed_allItems_nodes]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩)))
    · by_cases hκ : κ ∈ t.keys
      · obtain ⟨h0, -⟩ := (RTree.items_of_kn t).1 _ _ (own_cross hi hkeys hx hκ)
        obtain ⟨j, hj, he⟩ := hitem ⟨κ, some false, q⟩ h0
        have he' : (tItem t j).node = q := he
        rw [← he']; exact hbox j hj
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, treeBoxed_cross_old (kf := kf) (c := c) hi hx hκ, rfl⟩))
    · by_cases hκ : κ ∈ t.keys
      · have h0 := (RTree.items_of_kn t).2 _ _ _ (own_read hi hkeys hx hκ)
        obtain ⟨j, hj, he⟩ := hitem ⟨κ, none, q⟩ h0
        have he' : (tItem t j).node = q := he
        rw [← he']; exact hbox j hj
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(κ, q, d), treeBoxed_read_old (kf := kf) (c := c) hi hx hκ, rfl⟩)

end Record

end SymPlGH.Paper.Section14Record
