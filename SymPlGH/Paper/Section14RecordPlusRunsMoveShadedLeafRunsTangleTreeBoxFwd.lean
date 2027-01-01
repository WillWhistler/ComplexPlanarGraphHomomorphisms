module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxLetters

/-!
# The runs of a tree put into a box, taken forward (Lemma 14.39(d), Lemma 14.22)

For a tree put into a box (`Record.TreeBox`), every letter of the old record is taken forward (`tbFwd`): a letter of a
face to itself, a letter of an item of `t` to the letter at the same place of the near side of its crossing. The joins
of the old record go into runs of the new one (`Record.TreeBox.joinFwd`): a join of `t` runs through the two crossings
and the box, which pairs the two places as the tree joins the two letters. Every letter of the new record off the new
runs lies on the run of the image of its letter taken back (`Record.TreeBox.fwd_back`), so a letter and an end whose
images lie on one run lie on one run (`Record.TreeBox.linkEnd`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The letters of the old record taken forward** (see the head of the file). -/
def tbFwd (t : RTree) (kf : ℕ → ℕ) : WPos → WPos
  | .content f y => .content f y
  | .side κ c k => if κ ∈ t.keys then .side (kf (tIdx t κ c)) 0 k else .side κ c k


mutual
/-- **The sides of a crossing and a readout leaf of a tree are items of the tree.** -/
theorem RTree.items_of_kn : ∀ t : RTree,
    (∀ κ p, (κ, p) ∈ t.crossingsKN → (⟨κ, some false, p⟩ : RItem) ∈ t.ritems ∧ (⟨κ, some true, p⟩ : RItem) ∈ t.ritems) ∧
    (∀ κ p d, (κ, p, d) ∈ t.readoutsKND → (⟨κ, none, p⟩ : RItem) ∈ t.ritems)
  | .equality cs => RForest.items_of_kn cs
  | .crossing κ₀ p₀ inv c => by
    obtain ⟨ih₁, ih₂⟩ := RTree.items_of_kn c
    refine ⟨fun κ p h => ?_, fun κ p d h => ?_⟩
    · simp only [RTree.crossingsKN, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [RTree.ritems]
      · obtain ⟨a, b⟩ := ih₁ κ p h
        simp [RTree.ritems, a, b]
    · have := ih₂ κ p d h
      simp [RTree.ritems, this]
  | .readout κ₀ k₀ p₀ d₀ => by
    refine ⟨fun κ p h => by simp [RTree.crossingsKN] at h, fun κ p d h => ?_⟩
    simp only [RTree.readoutsKND, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [RTree.ritems]
  | .corner _ => ⟨fun κ p h => by simp [RTree.crossingsKN] at h, fun κ p d h => by simp [RTree.readoutsKND] at h⟩

theorem RForest.items_of_kn : ∀ cs : RForest,
    (∀ κ p, (κ, p) ∈ (RTree.equality cs).crossingsKN →
      (⟨κ, some false, p⟩ : RItem) ∈ (RTree.equality cs).ritems ∧ (⟨κ, some true, p⟩ : RItem) ∈ (RTree.equality cs).ritems) ∧
    (∀ κ p d, (κ, p, d) ∈ (RTree.equality cs).readoutsKND → (⟨κ, none, p⟩ : RItem) ∈ (RTree.equality cs).ritems)
  | .nil => ⟨fun κ p h => by simp [RTree.crossingsKN, RForest.crossingsKN] at h,
      fun κ p d h => by simp [RTree.readoutsKND, RForest.readoutsKND] at h⟩
  | .cons t rest => by
    obtain ⟨a₁, a₂⟩ := RTree.items_of_kn t
    obtain ⟨b₁, b₂⟩ := RForest.items_of_kn rest
    simp only [RTree.crossingsKN, RTree.readoutsKND, RTree.ritems] at b₁ b₂
    refine ⟨fun κ p h => ?_, fun κ p d h => ?_⟩
    · simp only [RTree.crossingsKN, RForest.crossingsKN, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨x, y⟩ := a₁ κ p h; simp [RTree.ritems, RForest.ritems, x, y]
      · obtain ⟨x, y⟩ := b₁ κ p h; simp [RTree.ritems, RForest.ritems, x, y]
    · simp only [RTree.readoutsKND, RForest.readoutsKND, List.mem_append] at h
      rcases h with h | h
      · have := a₂ κ p d h; simp [RTree.ritems, RForest.ritems, this]
      · have := b₂ κ p d h; simp [RTree.ritems, RForest.ritems, this]
end

theorem idx_of_mem {t : RTree} {it : RItem} (h : it ∈ t.ritems) : ∃ i, i < t.ritems.length ∧ tItem t i = it := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact ⟨i, hi, by unfold tItem; rw [List.getD_eq_getElem _ _ hi, he]⟩

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

namespace Record.TreeBox

variable (H : Record.TreeBox Cat K r r' t kf π)
include H

theorem item_eq_of_kc {i i' : ℕ} (hi : i < t.ritems.length) (hi' : i' < t.ritems.length)
    (hk : (tItem t i).key = (tItem t i').key) (hc : (tItem t i).sideCode = (tItem t i').sideCode) : i = i' := by
  have hnd := RTree.ritems_kc_nodup t H.tkeys
  have h := (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by simpa using hi)
    (hj := by simpa using hi')).mp
  apply h
  simp only [List.getElem_map]
  unfold tItem at hk hc
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at hk hc
  rw [hk, hc]

theorem tIdx_item {i : ℕ} (hi : i < t.ritems.length) : tIdx t (tItem t i).key (tItem t i).sideCode = i := by
  have hex : ∃ it ∈ t.ritems, decide (it.key = (tItem t i).key ∧ it.sideCode = (tItem t i).sideCode) = true :=
    ⟨tItem t i, tItem_mem hi, by simp⟩
  have hlt : tIdx t (tItem t i).key (tItem t i).sideCode < t.ritems.length := List.findIdx_lt_length_of_exists hex
  have hs := List.findIdx_getElem (w := hlt)
  simp only [decide_eq_true_eq] at hs
  have hgi : tItem t (tIdx t (tItem t i).key (tItem t i).sideCode) =
      t.ritems[tIdx t (tItem t i).key (tItem t i).sideCode]'hlt := by
    unfold tItem; exact List.getD_eq_getElem _ _ hlt
  refine H.item_eq_of_kc hlt hi ?_ ?_
  · rw [hgi]; exact hs.1
  · rw [hgi]; exact hs.2

/-- **The place of the box of a letter of an item of `t`.** -/
theorem slot_index {i k : ℕ} (hi : i < t.ritems.length) (hk : k < Record.itemLen Cat r (tItem t i).node) :
    ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = ((tItem t i).key, (tItem t i).sideCode, k) ∧
      (boxSlots Cat r t kf)[j]? = some (kf i, 1, Record.itemLen Cat r (tItem t i).node - 1 - k) := by
  obtain ⟨hl, -⟩ := mapTreePart_slots (Cat := Cat) H.back t H.slotOK
  have hmem : ((tItem t i).key, (tItem t i).sideCode, k) ∈ (treeSlots Cat r t).reverse := by
    rw [List.mem_reverse, treeSlots]
    exact List.mem_flatMap.mpr ⟨tItem t i, tItem_mem hi, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hmem
  have hj' : j < (boxSlots Cat r t kf).length := by rw [length_boxSlots]; simpa using hj
  obtain ⟨i', hi', k', hk', h1, h2⟩ := boxSlots_treeSlots (Cat := Cat) r t kf hj'
  have hjs : tbSlot Cat r t j = ((tItem t i).key, (tItem t i).sideCode, k) := by
    rw [tbSlot, List.getD_eq_getElem _ _ hj, hje]
  rw [tbSlot] at hjs
  rw [hjs, Prod.mk.injEq, Prod.mk.injEq] at h2
  obtain ⟨e1, e2, e3⟩ := h2
  have hii : i = i' := H.item_eq_of_kc hi hi' e1 e2
  subst hii
  refine ⟨j, by rw [← hl]; simpa using hj, ?_, ?_⟩
  · rw [tbSlot]; exact hjs
  · have hg : (boxSlots Cat r t kf).getD j (0, 0, 0) = (boxSlots Cat r t kf)[j] := List.getD_eq_getElem _ _ hj'
    rw [List.getElem?_eq_getElem hj', ← hg, h1]
    congr 3; omega

/-- The near letter `k` of the crossing of an item is joined to its far letter `L - 1 - k`. -/
theorem fresh_join {i k : ℕ} (hi : i < t.ritems.length) (hk : k < Record.itemLen Cat r (tItem t i).node) :
    Record.WJoin Cat K r' (.side (kf i) 0 k)
      (.side (kf i) 1 (Record.itemLen Cat r (tItem t i).node - 1 - k)) :=
  ⟨rfl, Or.inl ⟨(tItem t i).node, (H.crossNew _ _).mpr (Or.inr ⟨i, hi, rfl, rfl⟩), rfl, rfl,
    by rw [H.tbItemLen_eq]; exact hk, by rw [H.tbItemLen_eq]⟩⟩

/-- The letter of the box at a place of its target is joined to the letter of the new face at that place. -/
theorem box_tgt_join {j : ℕ} (hj : j < mapTreeLen Cat r.program t) {s : ℕ × ℕ × ℕ}
    (hs : (boxSlots Cat r t kf)[j]? = some s) :
    Record.WJoin Cat K r' (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)))
      (.side s.1 s.2.1 s.2.2) :=
  tgt_wJoin (Cat := Cat) (K := K) (by rw [H.flen]; omega) (by rw [H.tgt]; exact hj) (by rw [H.slotsBox]; exact hs)

/-- **The near letter of the crossing of an item lies on the run of the letter of the box at its place.** -/
theorem near_box {i k : ℕ} (hi : i < t.ritems.length) (hk : k < Record.itemLen Cat r (tItem t i).node) :
    ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = ((tItem t i).key, (tItem t i).sideCode, k) ∧
      Record.WLinked Cat K r' (.side (kf i) 0 k)
        (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))) := by
  obtain ⟨j, hj, hs, hb⟩ := H.slot_index hi hk
  exact ⟨j, hj, hs, (Relation.EqvGen.rel _ _ (H.fresh_join hi hk)).trans _ _ _
    (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (H.box_tgt_join hj hb)))⟩

/-- Two places of the box whose letters the tree joins lie on one run of the box. -/
theorem box_pair_linked {j j' : ℕ} (hj : j < mapTreeLen Cat r.program t) (hj' : j' < mapTreeLen Cat r.program t)
    (hJ : TJoin Cat r t (tbSlot Cat r t j) (tbSlot Cat r t j')) :
    Record.WLinked Cat K r' (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0)))
      (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j' (0, 0))) := by
  have hp := mapTreePart_of_tJoin (Cat := Cat) H.back H.slotOK H.tkeys hj hj' hJ
  have hpj := H.pair j hj
  rw [hp] at hpj
  have hl := H.tangle.link (.t j) (show j < _ by rw [H.tgt]; exact hj)
  rw [hpj] at hl
  exact linkedAt_wLinked (Cat := Cat) (K := K) (by rw [H.flen]; omega) hl

/-- **A letter of an item of `t` taken forward lies on the run of the letter of the box at its place.** -/
theorem fwd_item {i k : ℕ} (hi : i < t.ritems.length) (hk : k < Record.itemLen Cat r (tItem t i).node) :
    ∃ j, j < mapTreeLen Cat r.program t ∧ tbSlot Cat r t j = ((tItem t i).key, (tItem t i).sideCode, k) ∧
      Record.WLinked Cat K r' (tbFwd t kf (.side (tItem t i).key (tItem t i).sideCode k))
        (.content r.faces.length ((tgtL (tbW Cat r') (tbBox Cat K r r') 0).getD j (0, 0))) := by
  have hkey : (tItem t i).key ∈ t.keys := RTree.ritems_key_mem t _ (tItem_mem hi)
  have hf : tbFwd t kf (.side (tItem t i).key (tItem t i).sideCode k) = .side (kf i) 0 k := by
    simp only [tbFwd, if_pos hkey, H.tIdx_item hi]
  rw [hf]
  exact H.near_box hi hk

/-- **A join of `t` taken forward runs through the box.** -/
theorem tJoin_fwd {it it' : RItem} (hit : it ∈ t.ritems) (hit' : it' ∈ t.ritems) {k k' : ℕ}
    (hk : k < Record.itemLen Cat r it.node) (hk' : k' < Record.itemLen Cat r it'.node)
    (hJ : TJoin Cat r t (it.key, it.sideCode, k) (it'.key, it'.sideCode, k')) :
    Record.WLinked Cat K r' (tbFwd t kf (.side it.key it.sideCode k)) (tbFwd t kf (.side it'.key it'.sideCode k')) := by
  obtain ⟨i, hi, rfl⟩ := idx_of_mem hit
  obtain ⟨i', hi', rfl⟩ := idx_of_mem hit'
  obtain ⟨j, hj, hs, hl⟩ := H.fwd_item hi hk
  obtain ⟨j', hj', hs', hl'⟩ := H.fwd_item hi' hk'
  rw [← hs, ← hs'] at hJ
  exact hl.trans _ _ _ ((H.box_pair_linked hj hj' hJ).trans _ _ _ (Relation.EqvGen.symm _ _ hl'))

/-- **The joins of the old record go into runs of the new one.** -/
theorem joinFwd {u v : WPos} (h : Record.WJoin Cat K r u v) :
    Record.WLinked Cat K r' (tbFwd t kf u) (tbFwd t kf v) := by
  match u, v, h with
  | .content f a, .content f' b, ⟨hff, hf, φ, hj⟩ =>
    subst hff
    refine Relation.EqvGen.rel _ _ ⟨rfl, by rw [H.flen]; omega, φ, ?_⟩
    rw [H.prog, H.nodeTagged_eq, H.content f hf]; exact hj
  | .content f a, .side κ c k, ⟨hf, j, b, htg, hsl⟩ =>
    have hsl' : (Record.readingSlots Cat r' f)[j]? = some (nearSlot t kf (κ, c, k)) := by
      rw [H.slotsOld f hf, List.getElem?_map, hsl]; rfl
    have he : tbFwd t kf (.side κ c k) =
        .side (nearSlot t kf (κ, c, k)).1 (nearSlot t kf (κ, c, k)).2.1 (nearSlot t kf (κ, c, k)).2.2 := by
      simp only [tbFwd, nearSlot]; split <;> rfl
    rw [he]
    refine Relation.EqvGen.rel _ _ ⟨by rw [H.flen]; omega, j, b, ?_, hsl'⟩
    rw [H.prog, H.nodeTagged_eq, H.content f hf]; exact htg
  | .side κ c k, .side κ' c' k', ⟨hκ, hor⟩ =>
    subst hκ
    rcases hor with ⟨p, hp, rfl, rfl, hk, rfl⟩ | ⟨p, d, hp, rfl, rfl, hpr⟩
    · by_cases hκt : κ ∈ t.keys
      · have hkn := H.ownC κ p hp hκt
        obtain ⟨hn, hf⟩ := (RTree.items_of_kn t).1 κ p hkn
        exact H.tJoin_fwd hn hf hk (by simp only; omega)
          (Or.inl ⟨κ, p, hkn, k, hk, Or.inl ⟨rfl, rfl⟩⟩)
      · simp only [tbFwd, if_neg hκt]
        exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inl ⟨p, (H.crossNew κ p).mpr (Or.inl ⟨hp, hκt⟩), rfl, rfl,
          by rw [H.tbItemLen_eq]; exact hk, by rw [H.tbItemLen_eq]⟩⟩
    · by_cases hκt : κ ∈ t.keys
      · have hkn := H.ownR κ p d hp hκt
        have hit := (RTree.items_of_kn t).2 κ p d hkn
        obtain ⟨hpN, hsh⟩ := slotOK_readouts t H.slotOK _ hkn
        obtain ⟨a1, a2, -⟩ := readoutPairs_partner (Cat := Cat) H.back hpN hsh (Or.inl hpr)
        exact H.tJoin_fwd hit hit a1 a2 (Or.inr ⟨κ, p, d, hkn, k, k', rfl, rfl, Or.inl hpr⟩)
      · simp only [tbFwd, if_neg hκt]
        exact Relation.EqvGen.rel _ _ ⟨rfl, Or.inr ⟨p, d, (H.readNew κ p d).mpr ⟨hp, hκt⟩, rfl, rfl,
          by rw [H.tbReadoutPairs_eq]; exact hpr⟩⟩

theorem linkFwd {u v : WPos} (h : Record.WLinked Cat K r u v) :
    Record.WLinked Cat K r' (tbFwd t kf u) (tbFwd t kf v) := by
  induction h with
  | rel a b hab => exact H.joinFwd hab
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end Record.TreeBox

end SymPlGH.Paper.Section14Record
