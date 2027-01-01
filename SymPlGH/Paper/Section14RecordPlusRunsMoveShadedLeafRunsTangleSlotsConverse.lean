module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleSlotsBack

/-!
# Two places whose letters a tree joins are partners of its map (Lemma 14.40, Lemma 14.22)

For a tree with distinct keys the letters of its items are distinct (`treeSlots_nodup`). So two places whose letters
the tree joins are partners of the map, and a place whose letter is at an end goes to a marker
(`mapTreePart_of_tJoin`, `mapTreePart_of_tEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P}

mutual
theorem RTree.ritems_kc_nodup : ∀ t : RTree, t.keys.Nodup → (t.ritems.map fun it => (it.key, it.sideCode)).Nodup
  | .equality cs, h => RForest.ritems_kc_nodup cs h
  | .crossing κ p inv c, h => by
    have hnd : κ ∉ c.keys ∧ c.keys.Nodup := by simpa [RTree.keys] using h
    have ih := RTree.ritems_kc_nodup c hnd.2
    have hno : ∀ it ∈ c.ritems, it.key ≠ κ := fun it hit he => hnd.1 (he ▸ RTree.ritems_key_mem c it hit)
    simp only [RTree.ritems, List.map_cons, List.map_append, List.map_nil]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, Prod.mk.injEq, not_or, not_exists, not_and]
      refine ⟨fun it hit he _ => hno it hit he, ?_⟩
      simp [RItem.sideCode, nearSide, farSide]
    · refine List.Nodup.append ih (List.nodup_singleton _) ?_
      intro a ha hb
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨it, hit, he⟩ := List.mem_map.mp ha
      simp only [Prod.mk.injEq] at he
      exact hno it hit he.1
  | .readout _ _ _ _, _ => List.nodup_singleton _
  | .corner _, _ => List.nodup_nil

theorem RForest.ritems_kc_nodup : ∀ cs : RForest, cs.keys.Nodup →
    ((RTree.equality cs).ritems.map fun it => (it.key, it.sideCode)).Nodup
  | .nil, _ => List.nodup_nil
  | .cons t rest, h => by
    have hnd : t.keys.Nodup ∧ rest.keys.Nodup ∧ ∀ a ∈ t.keys, ∀ b ∈ rest.keys, a ≠ b := by
      simpa [RForest.keys, List.nodup_append] using h
    have h1 := RTree.ritems_kc_nodup t hnd.1
    have h2 := RForest.ritems_kc_nodup rest hnd.2.1
    simp only [RTree.ritems, RForest.ritems, List.map_append] at h1 h2 ⊢
    refine List.Nodup.append h1 h2 ?_
    intro a ha hb
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp ha
    obtain ⟨it', hit', he⟩ := List.mem_map.mp hb
    simp only [Prod.mk.injEq] at he
    have k1 := RTree.ritems_key_mem t it hit
    have k2 : it'.key ∈ rest.keys := by
      have := RTree.ritems_key_mem (.equality rest) it' (by simpa [RTree.ritems] using hit')
      simpa [RTree.keys] using this
    exact hnd.2.2 _ k1 _ k2 he.1.symm
end

/-- **The letters of the items of a tree with distinct keys are distinct.** -/
theorem treeSlots_nodup {r : Record} (t : RTree) (hk : t.keys.Nodup) : (treeSlots Cat r t).Nodup := by
  have hkc := RTree.ritems_kc_nodup t hk
  unfold treeSlots
  generalize t.ritems = l at hkc
  induction l with
  | nil => exact List.nodup_nil
  | cons it l ih =>
    simp only [List.map_cons, List.nodup_cons] at hkc
    simp only [List.flatMap_cons]
    refine List.Nodup.append ?_ (ih hkc.2) ?_
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · intro a ha hb
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨it', hit', hb'⟩ := List.mem_flatMap.mp hb
      obtain ⟨k', -, he⟩ := List.mem_map.mp hb'
      simp only [Prod.mk.injEq] at he
      exact hkc.1 (List.mem_map.mpr ⟨it', hit', by rw [he.1, he.2.1]⟩)

theorem getD_inj_of_nodup {α : Type} {l : List α} (hl : l.Nodup) (x : α) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i x = l.getD j x) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hl).mp h

variable {r : Record}

/-- **Two places whose letters a tree joins are partners of its map.** -/
theorem mapTreePart_of_tJoin (hB : Backward r.program) {t : RTree} (ht : SlotOK r t) (hk : t.keys.Nodup)
    {j j' : ℕ} (hj : j < mapTreeLen Cat r.program t) (hj' : j' < mapTreeLen Cat r.program t)
    (h : TJoin Cat r t ((treeSlots Cat r t).reverse.getD j (0, 0, 0)) ((treeSlots Cat r t).reverse.getD j' (0, 0, 0))) :
    mapTreePart Cat r.program t j = some j' := by
  obtain ⟨hl, hs⟩ := mapTreePart_slots (Cat := Cat) hB t ht
  have hU := keyedUnique_tree t hk
  have hR := slotOK_readouts t ht
  have hnd : (treeSlots Cat r t).reverse.Nodup := List.nodup_reverse.mpr (treeSlots_nodup t hk)
  cases hp : mapTreePart Cat r.program t j with
  | none => exact (TJoin.not_end hU h ((hs j hj).2 hp)).elim
  | some j'' =>
    obtain ⟨hlt, hjn⟩ := (hs j hj).1 j'' hp
    have he := TJoin.unique hB hU hR h hjn
    have := getD_inj_of_nodup hnd (0, 0, 0) (by simp [hl]; omega) (by simp [hl]; omega) he
    rw [this]

/-- **A place whose letter is at an end goes to a marker.** -/
theorem mapTreePart_of_tEnd (hB : Backward r.program) {t : RTree} (ht : SlotOK r t) (hk : t.keys.Nodup)
    {j : ℕ} (hj : j < mapTreeLen Cat r.program t)
    (h : TEnd Cat r t ((treeSlots Cat r t).reverse.getD j (0, 0, 0))) :
    mapTreePart Cat r.program t j = none := by
  obtain ⟨-, hs⟩ := mapTreePart_slots (Cat := Cat) hB t ht
  cases hp : mapTreePart Cat r.program t j with
  | none => rfl
  | some j'' => exact (TJoin.not_end (keyedUnique_tree t hk) ((hs j hj).1 j'' hp).2 h).elim

end SymPlGH.Paper.Section14Record
