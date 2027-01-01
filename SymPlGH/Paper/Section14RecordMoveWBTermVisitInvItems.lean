module

public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvNewItems

/-!
# The unshaded bigon on records: the items after the visit name the trees (Theorem 14.10, `The diagram`)

Every item of a reading after the visit is an item of a tree after the visit (`visitBase_itemsOfTrees`): a kept item
is a stretch item, on a hanging tree that at most got a crossing at its root, or an old item other than a side of
`κQ`, which the removal of `κQ` and the visit keep; a new item is a side of a new crossing. So the items are keyed
(`visitBase_itemsKeyed`): their keys and sides are distinct, since the kept ones are old items with keys below `b`
and the new ones are distinct with keys at or above `b`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

attribute [local instance] Classical.propDecidable

mutual
/-- The side of a crossing among the items of a tree has the key of a crossing of the tree. -/
theorem RTree.crossingKey_of_ritems : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.side.isSome →
    it.key ∈ t.crossingKeys
  | .equality cs, it, h, hs => RForest.crossingKey_of_ritems cs it h hs
  | .crossing key p inv c, it, h, hs => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    simp only [RTree.crossingKeys, List.mem_cons]
    rcases h with rfl | h | rfl
    · exact Or.inl rfl
    · exact Or.inr (RTree.crossingKey_of_ritems c it h hs)
    · exact Or.inl rfl
  | .readout key k p d, it, h, hs => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp at hs
  | .corner _, it, h, _ => by simp [RTree.ritems] at h
theorem RForest.crossingKey_of_ritems : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.side.isSome →
    it.key ∈ cs.crossingKeys
  | .nil, _, h, _ => by simp [RForest.ritems] at h
  | .cons t rest, it, h, hs => by
    simp only [RForest.ritems, RForest.crossingKeys, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.crossingKey_of_ritems t it h hs)
    · exact Or.inr (RForest.crossingKey_of_ritems rest it h hs)
end

mutual
/-- A readout leaf among the items of a tree has the key of a readout leaf of the tree. -/
theorem RTree.readoutKey_of_ritems : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.side = none →
    it.key ∈ t.readoutKeys
  | .equality cs, it, h, hs => RForest.readoutKey_of_ritems cs it h hs
  | .crossing key p inv c, it, h, hs => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    simp only [RTree.readoutKeys]
    rcases h with rfl | h | rfl
    · simp at hs
    · exact RTree.readoutKey_of_ritems c it h hs
    · simp at hs
  | .readout key k p d, it, h, _ => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp [RTree.readoutKeys]
  | .corner _, it, h, _ => by simp [RTree.ritems] at h
theorem RForest.readoutKey_of_ritems : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.side = none →
    it.key ∈ cs.readoutKeys
  | .nil, _, h, _ => by simp [RForest.ritems] at h
  | .cons t rest, it, h, hs => by
    simp only [RForest.ritems, RForest.readoutKeys, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.readoutKey_of_ritems t it h hs)
    · exact Or.inr (RForest.readoutKey_of_ritems rest it h hs)
end

mutual
theorem RTree.crossingKey_mem_keys : ∀ (t : RTree) (κ : ℕ), κ ∈ t.crossingKeys → κ ∈ t.keys
  | .equality cs, κ, h => RForest.crossingKey_mem_keys cs κ h
  | .crossing key _ _ c, κ, h => by
    simp only [RTree.crossingKeys, List.mem_cons] at h
    simp only [RTree.keys, List.mem_cons]
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (RTree.crossingKey_mem_keys c κ h)
  | .readout _ _ _ _, κ, h => by simp [RTree.crossingKeys] at h
  | .corner _, κ, h => by simp [RTree.crossingKeys] at h
theorem RForest.crossingKey_mem_keys : ∀ (cs : RForest) (κ : ℕ), κ ∈ cs.crossingKeys → κ ∈ cs.keys
  | .nil, κ, h => by simp [RForest.crossingKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.crossingKeys, RForest.keys, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.crossingKey_mem_keys t κ h)
    · exact Or.inr (RForest.crossingKey_mem_keys rest κ h)
end

mutual
theorem RTree.readoutKey_mem_keys : ∀ (t : RTree) (κ : ℕ), κ ∈ t.readoutKeys → κ ∈ t.keys
  | .equality cs, κ, h => RForest.readoutKey_mem_keys cs κ h
  | .crossing key _ _ c, κ, h => by
    simp only [RTree.readoutKeys] at h
    simp only [RTree.keys, List.mem_cons]
    exact Or.inr (RTree.readoutKey_mem_keys c κ h)
  | .readout _ _ _ _, κ, h => by simpa [RTree.readoutKeys, RTree.keys] using h
  | .corner _, κ, h => by simp [RTree.readoutKeys] at h
theorem RForest.readoutKey_mem_keys : ∀ (cs : RForest) (κ : ℕ), κ ∈ cs.readoutKeys → κ ∈ cs.keys
  | .nil, κ, h => by simp [RForest.readoutKeys] at h
  | .cons t rest, κ, h => by
    simp only [RForest.readoutKeys, RForest.keys, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (RTree.readoutKey_mem_keys t κ h)
    · exact Or.inr (RForest.readoutKey_mem_keys rest κ h)
end

theorem stretch_mem_of_lookup {β : Type} : ∀ (l : List (ℕ × β)) (e : ℕ) (x : β), l.lookup e = some x → (e, x) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: l, e, x, h => by
    simp only [List.lookup] at h
    split at h
    · next hk =>
      simp only [beq_iff_eq] at hk
      simp only [Option.some.injEq] at h
      subst hk h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (stretch_mem_of_lookup l e x h)

/-- **The key of an item of a keyed record is a key of its trees.** -/
theorem Record.key_mem_of_keyed {r : Record} (h : r.ItemsKeyed) {it : RItem} (hit : it ∈ r.allItems) :
    it.key ∈ r.rtrees.flatMap RTree.keys := by
  obtain ⟨-, hk⟩ := h
  obtain ⟨hc, hr⟩ := hk it hit
  cases hs : it.side with
  | some b =>
    have := hc (by simp [hs])
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.mp this
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.crossingKey_mem_keys t _ hκ⟩
  | none =>
    have := hr hs
    obtain ⟨t, ht, hκ⟩ := List.mem_flatMap.mp this
    exact List.mem_flatMap.mpr ⟨t, ht, RTree.readoutKey_mem_keys t _ hκ⟩

namespace WBVisitKeys

variable {r : Record} {V : WBVisitKeys}

/-! ## Items of the trees after the visit -/

theorem mem_visitBase_ritems_of_vertex {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) {it : RItem}
    (h : it ∈ (V.innerTree r v.2).ritems) : it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  refine List.mem_flatMap.mpr ⟨(V.vertexTree r v).2, ?_, ?_⟩
  · simp only [Record.rtrees, visitBase_vertexTrees, visitBase_stretches, List.mem_append, List.map_map]
    exact Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · rw [vertexTree_snd]
    split
    · simp only [RTree.ritems, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl h)
    · exact h

theorem mem_visitBase_ritems_of_stretch {s : ℕ × List (Bool × RTree)} (hs : s ∈ r.stretches) {u : Bool × RTree}
    (hu : u ∈ s.2) {it : RItem} (h : it ∈ u.2.ritems) : it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  have hs' : V.stretchAfter r s ∈ (V.visitBase r).stretches := by
    simp only [visitBase_stretches]; exact List.mem_map.mpr ⟨s, hs, rfl⟩
  unfold stretchAfter at hs'
  split at hs'
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hu
    refine List.mem_flatMap.mpr ⟨RTree.crossing (V.fringeKey r s.1 j) V.PQ false s.2[j].2, ?_, ?_⟩
    · simp only [Record.rtrees, List.mem_append, List.mem_flatMap, List.mem_map]
      refine Or.inr ⟨_, hs', (s.2[j].1, RTree.crossing (V.fringeKey r s.1 j) V.PQ false s.2[j].2), ?_, rfl⟩
      exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
    · simp only [RTree.ritems, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl h)
  · exact List.mem_flatMap.mpr ⟨u.2, by
      simp only [Record.rtrees, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨s, hs', u, hu, rfl⟩, h⟩

/-- An old item other than a side of `κQ` is an item of the trees after the visit. -/
theorem mem_visitBase_ritems_of_old {it : RItem} (h : it ∈ r.rtrees.flatMap RTree.ritems) (hk : it.key ≠ V.kQ) :
    it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  obtain ⟨t, ht, hit⟩ := List.mem_flatMap.mp h
  simp only [Record.rtrees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨s, hs, u, hu, rfl⟩
  · exact mem_visitBase_ritems_of_vertex hv
      (RTree.mem_ritems_visitLeaves _ _ _ _ (RTree.mem_ritems_dropKey _ _ _ hit hk))
  · exact mem_visitBase_ritems_of_stretch hs hu hit

/-- A stretch item is an item of the trees after the visit. -/
theorem mem_visitBase_ritems_of_stretchItems {e : ℕ} {it : RItem} (h : it ∈ r.stretchItems e) :
    it ∈ (V.visitBase r).rtrees.flatMap RTree.ritems := by
  unfold Record.stretchItems at h
  obtain ⟨u, hu, hit⟩ := List.mem_flatMap.mp h
  cases hl : r.stretches.lookup e with
  | none => rw [hl] at hu; simp at hu
  | some l =>
    rw [hl] at hu
    obtain ⟨s, hs, rfl, rfl⟩ : ∃ s ∈ r.stretches, s.1 = e ∧ s.2 = l :=
      ⟨(e, l), stretch_mem_of_lookup _ e l hl, rfl, rfl⟩
    exact mem_visitBase_ritems_of_stretch hs hu hit

end WBVisitKeys

end SymPlGH.Paper.Section14Record
