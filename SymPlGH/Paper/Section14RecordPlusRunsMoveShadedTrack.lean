module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedReroot
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRootItems
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitInvItems
public import SymPlGH.Paper.Section14RecordMoveShadedReadingWords
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps

/-!
# The items of the shaded bigon after the re-rooting read their old strings (proof of Lemma 14.23)

The passage that an item reads (`Record.passOf`) is the passage of the first crossing of its key in the trees, that is
the passage listed for the key (`Record.passOf_eq_lookup`). After the re-rooting of the shaded bigon (`Record.sbRr`),
an item relabelled at the keys of the two paths reads the side of the crossing at the other end with the other
passage, hence its old string (`Record.sbRr_itemWord`); the relabelling is the re-keying of the move
(`Record.sbRr_relabel`, `Record.sbRR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## The passage of a key -/

mutual
theorem RTree.invOf_eq_lookupKI (key : ℕ) : ∀ t : RTree, t.invOf key = t.crossingsKI.lookup key
  | .equality cs => RForest.invOf_eq_lookupKI key cs
  | .crossing k p inv c => by
    simp only [RTree.invOf, RTree.crossingsKI, List.lookup_cons]
    by_cases h : k = key
    · subst h; simp
    · have : (key == k) = false := by simpa using (Ne.symm h)
      rw [if_neg h, this, RTree.invOf_eq_lookupKI key c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl
theorem RForest.invOf_eq_lookupKI (key : ℕ) : ∀ cs : RForest, cs.invOf key = cs.crossingsKI.lookup key
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.invOf, RForest.crossingsKI, List.lookup_append, RTree.invOf_eq_lookupKI key t,
      RForest.invOf_eq_lookupKI key rest]
    cases List.lookup key t.crossingsKI <;> rfl
end

theorem reduceOption_headD_lookup (key : ℕ) : ∀ ts : List RTree,
    (ts.map (RTree.invOf key)).reduceOption.headD false = ((ts.flatMap RTree.crossingsKI).lookup key).getD false
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.flatMap_cons, List.lookup_append, ← RTree.invOf_eq_lookupKI]
    cases h : t.invOf key with
    | none => simpa [List.reduceOption_cons_of_none] using reduceOption_headD_lookup key ts
    | some b => simp [List.reduceOption_cons_of_some]

/-- **The passage that an item reads is the passage listed for its key.** -/
theorem Record.passOf_eq_lookup (r : Record) (key : ℕ) :
    r.passOf key = ((Record.crossingInvs r).lookup key).getD false := by
  unfold Record.passOf Record.crossingInvs
  exact reduceOption_headD_lookup key r.rtrees

mutual
theorem RTree.side_crossingsKI : ∀ (t : RTree) (it : RItem), it ∈ t.ritems → it.side.isSome →
    ∃ v, (it.key, v) ∈ t.crossingsKI
  | .equality cs, it, h, hs => RForest.side_crossingsKI cs it h hs
  | .crossing k p inv c, it, h, hs => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append, List.mem_singleton] at h
    rcases h with rfl | h | rfl | h
    · exact ⟨inv, by simp [RTree.crossingsKI]⟩
    · obtain ⟨v, hv⟩ := RTree.side_crossingsKI c it h hs
      exact ⟨v, by simp [RTree.crossingsKI, hv]⟩
    · exact ⟨inv, by simp [RTree.crossingsKI]⟩
    · simp at h
  | .readout _ _ _ _, it, h, hs => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h; simp at hs
  | .corner _, it, h, _ => by simp [RTree.ritems] at h
theorem RForest.side_crossingsKI : ∀ (cs : RForest) (it : RItem), it ∈ cs.ritems → it.side.isSome →
    ∃ v, (it.key, v) ∈ cs.crossingsKI
  | .nil, it, h, _ => by simp [RForest.ritems] at h
  | .cons t rest, it, h, hs => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨v, hv⟩ := RTree.side_crossingsKI t it h hs
      exact ⟨v, by simp [RForest.crossingsKI, hv]⟩
    · obtain ⟨v, hv⟩ := RForest.side_crossingsKI rest it h hs
      exact ⟨v, by simp [RForest.crossingsKI, hv]⟩
end

theorem lookup_ne_none_of_mem {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {v : β}, (k, v) ∈ l → l.lookup k ≠ none
  | [], _, _, h => absurd h List.not_mem_nil
  | (j, c) :: l, k, v, h => by
    rw [List.lookup_cons]
    by_cases hkj : k = j
    · subst hkj; simp
    · have : (k == j) = false := by simpa using hkj
      rw [this]
      rcases List.mem_cons.mp h with e | h
      · simp only [Prod.mk.injEq] at e; exact absurd e.1 hkj
      · exact lookup_ne_none_of_mem h

/-! ## The items after the re-rooting -/

section Items

variable {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) (h : SBShape r d)
  {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)
include hI h

/-- A readout item of a reading has a key on no path of the re-rooting. -/
theorem sb_readout_off {it : RItem} (hit : it ∈ r.allItems) (hs : it.side = none) : it.key ∉ sbPath r d := by
  intro hS
  obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  have hrk : it.key ∈ t.readoutKeys := RTree.readoutKey_of_ritems t it hit' hs
  rw [← RTree.readoutKeys_map] at hrk
  have hall := (flatMap_keys_perm r.trees).nodup_iff.mp hI.keysNodup
  have hcr : it.key ∈ (r.trees.flatMap RTree.crossData).map Prod.fst := by
    have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
    have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
    have hsub : ∀ v ∈ r.vertexTrees, ∀ x ∈ v.2.crossData.map Prod.fst,
        x ∈ (r.trees.flatMap RTree.crossData).map Prod.fst := by
      intro v hv x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv), hc⟩)
    rcases List.mem_append.mp hS with hS | hS
    · rw [Record.sbParts_vx] at hS
      exact hsub _ hmx _ (sbRerootAt_path_cross _ _ _ _ h.rootX _ hS)
    · rw [Record.sbParts_vy] at hS
      exact hsub _ hmy _ (sbRerootAt_path_cross _ _ _ _ h.rootY _ hS)
  obtain ⟨c, hc, e⟩ := List.mem_map.mp hrk
  exact (List.nodup_append.mp hall).2.2 _ hcr _
    (List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨t, ht, hc⟩, rfl⟩) (by rw [e])

omit hI h in
theorem sb_path_lt (hI : RunInv K r) (h : SBShape r d) : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
  intro κ hκ
  rcases List.mem_append.mp hκ with hκ | hκ
  · have := sb_vx_path_keys h κ hκ
    have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
    exact r.keys_lt_sbKeyBound _ (List.mem_append_left _ (List.mem_map_of_mem hmx)) κ this
  · have := sb_vy_path_keys h κ hκ
    have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
    exact r.keys_lt_sbKeyBound _ (List.mem_append_left _ (List.mem_map_of_mem hmy)) κ this

/-- **The relabelling of the re-rooting is the re-keying of the move.** -/
theorem Record.sbRr_relabel {it : RItem} (hit : it ∈ r.allItems) :
    relabel r.sbKeyBound (r.sbRrKeys d) it = r.sbRR d it := by
  have hk := key_lt_of_allItems' hit
  have hS := sb_path_lt hI h
  have hxl : ∀ κ ∈ (r.sbParts d).vx.2, κ < r.sbKeyBound := fun κ hκ => hS κ (List.mem_append_left _ hκ)
  have hyl : ∀ κ ∈ (r.sbParts d).vy.2, κ < r.sbKeyBound := fun κ hκ => hS κ (List.mem_append_right _ hκ)
  unfold relabel Record.sbRR
  simp only [Record.sbRrKeys_iff]
  rcases hs : it.side with _ | s
  · have hoff := sb_readout_off hI h hit hs
    rw [if_neg hoff]
    simp [RItem.reroot, hs]
  · by_cases hy : it.key ∈ (r.sbParts d).vy.2
    · have hS' : it.key ∈ sbPath r d := List.mem_append_right _ hy
      rw [if_pos hS']
      have hnx : r.sbKeyBound + it.key ∉ (r.sbParts d).vx.2 := fun hm => by have := hxl _ hm; omega
      simp [RItem.reroot, hs, hy, hnx]
    · by_cases hx : it.key ∈ (r.sbParts d).vx.2
      · have hS' : it.key ∈ sbPath r d := List.mem_append_left _ hx
        rw [if_pos hS']
        simp [RItem.reroot, hs, hy, hx]
      · have hS' : it.key ∉ sbPath r d := fun hm => (List.mem_append.mp hm).elim hx hy
        rw [if_neg hS']
        simp [RItem.reroot, hy, hx]

/-- **An item relabelled by the re-rooting reads its old string.** -/
theorem Record.sbRr_itemWord {it : RItem} (hit : it ∈ r.allItems) :
    (r.sbRr d ops).itemWord (relabel r.sbKeyBound (r.sbRrKeys d) it) = r.itemWord it := by
  have hRI := Record.sbRr_rerootItems hI h ops
  have hk := key_lt_of_allItems' hit
  have hn := Record.item_node_lt hI hit
  obtain ⟨more, hmore⟩ : ∃ more, (r.sbRr d ops).program = r.program ++ more := by
    obtain ⟨m₁, h₁⟩ := (Record.sb_extends hI d).program
    obtain ⟨m₂, h₂, -⟩ := sbF_program r d ops
    exact ⟨m₁ ++ m₂, by show (r.sbF d ops).program = _; rw [h₂, h₁, List.append_assoc]⟩
  have hw : ∀ i, crossWord (r.sbRr d ops).program it.node i = crossWord r.program it.node i := fun i => by
    unfold crossWord; rw [hmore, WordProgram.word_append _ _ hn]
  have hw' : (r.sbRr d ops).program.word it.node = r.program.word it.node := by
    rw [hmore, WordProgram.word_append _ _ hn]
  have hinv := hRI.invs it.key hk
  have hold : Record.crossingInvs (r.sbR d ops) = Record.crossingInvs r := rfl
  rw [hold] at hinv
  rw [Record.itemWord_by, Record.itemWord_by]
  unfold relabel itemWordBy
  simp only [Record.passOf_eq_lookup]
  rcases hs : it.side with _ | s
  · have hoff := sb_readout_off hI h hit hs
    rw [if_neg (by rw [Record.sbRrKeys_iff]; exact hoff)]
    simp [hs, hw']
  · by_cases hS : r.sbKeyBound + it.key ∈ r.sbRrKeys d
    · rw [if_pos hS]
      unfold rerootKey at hinv
      rw [if_pos hS] at hinv
      simp only [hs, Option.map_some]
      rw [hinv]
      cases hl : (Record.crossingInvs r).lookup it.key with
      | none =>
        exfalso
        obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
        obtain ⟨v, hv⟩ := RTree.side_crossingsKI t it hit' (by rw [hs]; rfl)
        exact lookup_ne_none_of_mem (List.mem_flatMap.mpr ⟨t, ht, hv⟩) hl
      | some v =>
        cases s <;> simp [hw, hS, crossWord_not, dualWord_dualWord_sb]
    · rw [if_neg hS]
      unfold rerootKey at hinv
      rw [if_neg hS] at hinv
      simp only [hs]
      rw [hinv]
      cases hl : (Record.crossingInvs r).lookup it.key <;> cases s <;> simp [hw, hS]


/-- **An item relabelled by the re-rooting reads its old item of the program.** -/
theorem Record.sbRr_itemOf {it : RItem} (hit : it ∈ r.allItems) :
    (r.sbRr d ops).itemOf (relabel r.sbKeyBound (r.sbRrKeys d) it) = r.itemOf it := by
  have hRI := Record.sbRr_rerootItems hI h ops
  have hk := key_lt_of_allItems' hit
  have hinv := hRI.invs it.key hk
  have hold : Record.crossingInvs (r.sbR d ops) = Record.crossingInvs r := rfl
  rw [hold] at hinv
  have e : ∀ (R : Record) (it : RItem), R.itemOf it = (match it.side with
      | some false => Item.node it.node (!R.passOf it.key)
      | some true => Item.node it.node (R.passOf it.key)
      | none => Item.node it.node false) := fun R it => rfl
  rw [e, e]
  simp only [Record.passOf_eq_lookup]
  unfold relabel
  rcases hs : it.side with _ | s
  · have hoff := sb_readout_off hI h hit hs
    rw [if_neg (by rw [Record.sbRrKeys_iff]; exact hoff)]
    simp [hs]
  · by_cases hS : r.sbKeyBound + it.key ∈ r.sbRrKeys d
    · rw [if_pos hS]
      unfold rerootKey at hinv
      rw [if_pos hS] at hinv
      simp only [hs, Option.map_some]
      rw [hinv]
      cases hl : (Record.crossingInvs r).lookup it.key with
      | none =>
        exfalso
        obtain ⟨t, ht, hit'⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
        obtain ⟨v, hv⟩ := RTree.side_crossingsKI t it hit' (by rw [hs]; rfl)
        exact lookup_ne_none_of_mem (List.mem_flatMap.mpr ⟨t, ht, hv⟩) hl
      | some v =>
        cases s <;> simp [hS]
    · rw [if_neg hS]
      unfold rerootKey at hinv
      rw [if_neg hS] at hinv
      simp only [hs]
      rw [hinv]
      cases hl : (Record.crossingInvs r).lookup it.key <;> cases s <;> simp [hS]

end Items

end SymPlGH.Paper.Section14Record
