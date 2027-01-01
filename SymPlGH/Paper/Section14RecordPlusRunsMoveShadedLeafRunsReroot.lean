module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedTrack
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeys
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape

/-!
# The runs of the shaded doubled leaf: the re-rooting (Lemma 14.39(d))

The shaded doubled leaf re-roots the trees of the two ends of its bigon as the shaded bigon does: on a record with
the program of the record `R` after the move (`Record.slR`), the record `Record.slRr` has the two re-rooted trees in
place of the old ones and every item of every reading relabelled at the keys of the two paths moved by the key bound;
with the expressions of `R` it is the record of the start of the row (`Record.slRrE`). The re-rooting is a renaming of
the letters of the items (`Record.slRr_rerootItems`), and a relabelled item reads its old string
(`Record.slRr_itemWord`) and its old item of the program (`Record.slRr_itemOf`); the relabelling is the re-keying of
the move (`Record.slRr_relabel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

namespace Record

variable (r R : Record) (d : ℕ)

/-- The record with the program of the record  after the move. -/
def slR : Record := { r with program := R.program }

/-- **The record after the re-rooting of the shaded doubled leaf**: the program of , the two vertex trees of the
bigon re-rooted, every item of every reading relabelled. -/
def slRr : Record :=
  { r.slR R with
    vertexTrees := r.sbRrTrees d
    faces := r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2) }

/-- **The record of the start of the row**: the record after the re-rooting with the expressions of . -/
def slRrE : Record := { r.slRr R d with exprs := R.exprs }

end Record

section Facts

variable {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI in
theorem slX_keys_nodup' (hn : (r.trees.flatMap RTree.keys).Nodup) : (r.sbX d).keys.Nodup := by
  have hm : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
  exact flatMap_nodup_mem hn _ (List.mem_append_left _ (List.mem_map_of_mem hm))

omit hI in
theorem slY_keys_nodup' (hn : (r.trees.flatMap RTree.keys).Nodup) : (r.sbY d).keys.Nodup := by
  have hm : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
  exact flatMap_nodup_mem hn _ (List.mem_append_left _ (List.mem_map_of_mem hm))

omit hI in
theorem sl_vx_path_keys : ∀ κ ∈ (r.sbParts d).vx.2, κ ∈ (r.sbX d).keys := by
  intro κ hκ
  rw [Record.sbParts_vx] at hκ
  exact sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX κ hκ

omit hI in
theorem sl_vy_path_keys : ∀ κ ∈ (r.sbParts d).vy.2, κ ∈ (r.sbY d).keys := by
  intro κ hκ
  rw [Record.sbParts_vy] at hκ
  exact sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootY κ hκ

/-- The keys of the tree of `x` lie on no path of `y`, and conversely. -/
theorem sl_X_off_vy : ∀ κ ∈ (r.sbX d).keys, κ ∉ (r.sbParts d).vy.2 := by
  intro κ hκ hy
  obtain ⟨hnd, -⟩ := Record.sl_old_parts hI h
  refine count_two_false hnd hκ (sl_vy_path_keys h κ hy) (A := (r.sbX d).keys) (B := (r.sbY d).keys) ?_
  · have := sl_vy_path_keys h κ hy
    simp only [List.count_append]; omega

theorem sl_Y_off_vx : ∀ κ ∈ (r.sbY d).keys, κ ∉ (r.sbParts d).vx.2 := by
  intro κ hκ hx
  obtain ⟨hnd, -⟩ := Record.sl_old_parts hI h
  refine count_two_false hnd (sl_vx_path_keys h κ hx) hκ (A := (r.sbX d).keys) (B := (r.sbY d).keys) ?_
  simp only [List.count_append]; omega

/-- The keys of the other vertex trees lie on no path. -/
theorem sl_other_off {k : ℕ} (hk : k < r.vertexTrees.length) (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy) :
    ∀ κ ∈ (r.vertexTrees.getD k (0, .equality .nil)).2.keys, κ ∉ sbPath r d := by
  intro κ hκ hS
  obtain ⟨hnd, -⟩ := Record.sl_old_parts hI h
  have hO : κ ∈ Record.sbOtherVKeys r d := by
    unfold Record.sbOtherVKeys
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨k, ?_, rfl⟩, hκ⟩
    simp [List.mem_filter, hk, h1, h2]
  rcases List.mem_append.mp hS with hS | hS
  · refine count_two_false hnd hO (sl_vx_path_keys h κ hS) (A := Record.sbOtherVKeys r d) (B := (r.sbX d).keys) ?_
    simp only [List.count_append]; omega
  · refine count_two_false hnd hO (sl_vy_path_keys h κ hS) (A := Record.sbOtherVKeys r d) (B := (r.sbY d).keys) ?_
    simp only [List.count_append]; omega

/-- The keys of the hanging trees lie on no path. -/
theorem sl_stretch_off {t : RTree} (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) :
    ∀ κ ∈ t.keys, κ ∉ sbPath r d := by
  intro κ hκ hS
  have hk := hI.keysNodup
  unfold Record.rtrees at hk
  rw [List.flatMap_append] at hk
  have hd := (List.nodup_append.mp hk).2.2
  have hκ' : κ ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys :=
    List.mem_flatMap.mpr ⟨t, ht, hκ⟩
  have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
  have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
  rcases List.mem_append.mp hS with hS | hS
  · exact hd κ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hmx, sl_vx_path_keys h κ hS⟩) κ hκ' rfl
  · exact hd κ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hmy, sl_vy_path_keys h κ hS⟩) κ hκ' rfl

theorem slRr_x_cross :
    (r.sbParts d).vx.1.2.crossData.Perm ((r.sbX d).crossData.map (crossFlip r.sbKeyBound (sbPath r d))) := by
  have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX (slX_keys_nodup' h hI.keysNodup)
  rw [← Record.sbParts_vx] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left fun c hc => ?_))
  exact (crossFlip_append_of_not_mem (sl_X_off_vy hI h c.1 (RTree.key_mem_of_crossData _ c hc))).symm

theorem slRr_y_cross :
    (r.sbParts d).vy.1.2.crossData.Perm ((r.sbY d).crossData.map (crossFlip r.sbKeyBound (sbPath r d))) := by
  have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY (slY_keys_nodup' h hI.keysNodup)
  rw [← Record.sbParts_vy] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left fun c hc => ?_))
  exact (crossFlip_append_of_not_mem' (sl_Y_off_vx hI h c.1 (RTree.key_mem_of_crossData _ c hc))).symm

omit hI in
theorem slRrTrees_getD_x : (r.sbRrTrees d).getD (r.sbParts d).ix (0, .equality .nil) = (r.sbParts d).vx.1 := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt), List.getElem_set_self]

omit hI in
theorem slRrTrees_getD_y : (r.sbRrTrees d).getD (r.sbParts d).iy (0, .equality .nil) = (r.sbParts d).vy.1 := by
  unfold Record.sbRrTrees
  rw [List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]

omit hI in
theorem slRrTrees_getD_other {k : ℕ} (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy) :
    (r.sbRrTrees d).getD k (0, .equality .nil) = r.vertexTrees.getD k (0, .equality .nil) := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ (Ne.symm h2), list_getD_set_ne _ _ _ (Ne.symm h1)]

omit hI h in
theorem slRrTrees_length : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]

theorem slRr_vcross (R : Record) :
    ((r.slRr R d).vertexTrees.flatMap fun v => v.2.crossData).Perm
      ((r.vertexTrees.flatMap fun v => v.2.crossData).map (crossFlip r.sbKeyBound (sbPath r d))) := by
  show ((r.sbRrTrees d).flatMap fun v => v.2.crossData).Perm _
  have hl : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]
  have hv' := flatMap_perm_two (r.sbRrTrees d) (fun v => v.2.crossData) (0, .equality .nil)
    (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hv := flatMap_perm_two r.vertexTrees (fun v => v.2.crossData) (0, .equality .nil) h.ix_lt h.iy_lt h.ix_ne
  have ho : (((List.range (r.sbRrTrees d).length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧
      k ≠ (r.sbParts d).iy)).map fun k => (r.sbRrTrees d).getD k (0, .equality .nil)) = sbOthersV r d := by
    rw [hl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact slRrTrees_getD_other h hk.2.1 hk.2.2
  rw [ho, slRrTrees_getD_x h, slRrTrees_getD_y h] at hv'
  refine hv'.trans (List.Perm.trans ?_ (hv.map _).symm)
  rw [List.map_append, List.map_append]
  refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.append (slRr_x_cross hI h) (slRr_y_cross hI h))
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v hv => (map_crossFlip_of_not fun c hc => ?_).symm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
  exact sl_other_off hI h hk.1 hk.2.1 hk.2.2 c.1 (RTree.key_mem_of_crossData _ c hc)

theorem slRr_vread (R : Record) :
    ((r.slRr R d).vertexTrees.flatMap fun v => v.2.readoutsKND).Perm
      (r.vertexTrees.flatMap fun v => v.2.readoutsKND) := by
  show ((r.sbRrTrees d).flatMap fun v => v.2.readoutsKND).Perm _
  have hl : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]
  have hv' := flatMap_perm_two (r.sbRrTrees d) (fun v => v.2.readoutsKND) (0, .equality .nil)
    (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hv := flatMap_perm_two r.vertexTrees (fun v => v.2.readoutsKND) (0, .equality .nil) h.ix_lt h.iy_lt h.ix_ne
  have ho : (((List.range (r.sbRrTrees d).length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧
      k ≠ (r.sbParts d).iy)).map fun k => (r.sbRrTrees d).getD k (0, .equality .nil)) = sbOthersV r d := by
    rw [hl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact slRrTrees_getD_other h hk.2.1 hk.2.2
  rw [ho, slRrTrees_getD_x h, slRrTrees_getD_y h] at hv'
  refine hv'.trans (List.Perm.trans ?_ hv.symm)
  refine List.Perm.append (List.Perm.refl _) (List.Perm.append ?_ ?_)
  · rw [Record.sbParts_vx]; exact sbRerootAt_readouts_perm _ _ _ _ h.rootX
  · rw [Record.sbParts_vy]; exact sbRerootAt_readouts_perm _ _ _ _ h.rootY

/-- **The re-rooting of the shaded bigon is a renaming of the letters of the items.** -/
theorem Record.slRr_rerootItems (R : Record) :
    Record.RerootItems r.sbKeyBound (r.sbRrKeys d) (r.slR R) (r.slRr R d) := by
  refine Record.rerootItems_of_trees (S := sbPath r d) rfl rfl rfl rfl (Record.sbRrKeys_iff r d) ?_ ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
    have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
    have hsub : ∀ v ∈ r.vertexTrees, ∀ x ∈ v.2.crossData.map Prod.fst,
        x ∈ ((r.slR R).trees.flatMap RTree.crossData).map Prod.fst := by
      intro v hv x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨v.2, List.mem_append_left _ (List.mem_map_of_mem hv), hc⟩)
    rcases List.mem_append.mp hκ with hκ | hκ
    · rw [Record.sbParts_vx] at hκ
      exact hsub _ hmx κ (sbRerootAt_path_cross _ _ _ _ h.rootX κ hκ)
    · rw [Record.sbParts_vy] at hκ
      exact hsub _ hmy κ (sbRerootAt_path_cross _ _ _ _ h.rootY κ hκ)
  · exact hI.keysNodup
  · exact r.keys_lt_sbKeyBound
  · intro it hit
    unfold Record.sbKeyBound
    exact lt_foldr_max_succ _ _ (List.mem_append_right _ (List.mem_map_of_mem hit))
  · show ((r.slRr R d).vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.crossData |>.Perm (((r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.crossData).map (crossFlip r.sbKeyBound (sbPath r d)))
    rw [List.flatMap_append, List.flatMap_append, List.map_append, List.flatMap_map, List.flatMap_map]
    refine List.Perm.append (slRr_vcross hI h R) (List.Perm.of_eq ?_)
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t ht => (map_crossFlip_of_not fun c hc => ?_).symm
    exact sl_stretch_off hI h ht c.1 (RTree.key_mem_of_crossData _ c hc)
  · show ((r.slRr R d).vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.readoutsKND |>.Perm
        ((r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.readoutsKND)
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    exact List.Perm.append (slRr_vread hI h R) (List.Perm.refl _)


/-- A readout item of a reading has a key on no path of the re-rooting. -/
theorem sl_readout_off {it : RItem} (hit : it ∈ r.allItems) (hs : it.side = none) : it.key ∉ sbPath r d := by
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
theorem sl_path_lt (hI : RunInv K r) (h : SLShape r d) : ∀ κ ∈ sbPath r d, κ < r.sbKeyBound := by
  intro κ hκ
  rcases List.mem_append.mp hκ with hκ | hκ
  · have := sl_vx_path_keys h κ hκ
    have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
    exact r.keys_lt_sbKeyBound _ (List.mem_append_left _ (List.mem_map_of_mem hmx)) κ this
  · have := sl_vy_path_keys h κ hκ
    have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
    exact r.keys_lt_sbKeyBound _ (List.mem_append_left _ (List.mem_map_of_mem hmy)) κ this

/-- **The relabelling of the re-rooting is the re-keying of the move.** -/
theorem Record.slRr_relabel {it : RItem} (hit : it ∈ r.allItems) :
    relabel r.sbKeyBound (r.sbRrKeys d) it = r.sbRR d it := by
  have hk := key_lt_of_allItems' hit
  have hS := sl_path_lt hI h
  have hxl : ∀ κ ∈ (r.sbParts d).vx.2, κ < r.sbKeyBound := fun κ hκ => hS κ (List.mem_append_left _ hκ)
  have hyl : ∀ κ ∈ (r.sbParts d).vy.2, κ < r.sbKeyBound := fun κ hκ => hS κ (List.mem_append_right _ hκ)
  unfold relabel Record.sbRR
  simp only [Record.sbRrKeys_iff]
  rcases hs : it.side with _ | s
  · have hoff := sl_readout_off hI h hit hs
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
theorem Record.slRr_itemWord {R : Record} (hRp : ∃ more, R.program = r.program ++ more) {it : RItem}
    (hit : it ∈ r.allItems) :
    (r.slRr R d).itemWord (relabel r.sbKeyBound (r.sbRrKeys d) it) = r.itemWord it := by
  have hRI := Record.slRr_rerootItems hI h R
  have hk := key_lt_of_allItems' hit
  have hn := Record.item_node_lt hI hit
  obtain ⟨more, hmore⟩ : ∃ more, (r.slRr R d).program = r.program ++ more := hRp
  have hw : ∀ i, crossWord (r.slRr R d).program it.node i = crossWord r.program it.node i := fun i => by
    unfold crossWord; rw [hmore, WordProgram.word_append _ _ hn]
  have hw' : (r.slRr R d).program.word it.node = r.program.word it.node := by
    rw [hmore, WordProgram.word_append _ _ hn]
  have hinv := hRI.invs it.key hk
  have hold : Record.crossingInvs (r.slR R) = Record.crossingInvs r := rfl
  rw [hold] at hinv
  rw [Record.itemWord_by, Record.itemWord_by]
  unfold relabel itemWordBy
  simp only [Record.passOf_eq_lookup]
  rcases hs : it.side with _ | s
  · have hoff := sl_readout_off hI h hit hs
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
theorem Record.slRr_itemOf {R : Record} {it : RItem} (hit : it ∈ r.allItems) :
    (r.slRr R d).itemOf (relabel r.sbKeyBound (r.sbRrKeys d) it) = r.itemOf it := by
  have hRI := Record.slRr_rerootItems hI h R
  have hk := key_lt_of_allItems' hit
  have hinv := hRI.invs it.key hk
  have hold : Record.crossingInvs (r.slR R) = Record.crossingInvs r := rfl
  rw [hold] at hinv
  have e : ∀ (R : Record) (it : RItem), R.itemOf it = (match it.side with
      | some false => Item.node it.node (!R.passOf it.key)
      | some true => Item.node it.node (R.passOf it.key)
      | none => Item.node it.node false) := fun R it => rfl
  rw [e, e]
  simp only [Record.passOf_eq_lookup]
  unfold relabel
  rcases hs : it.side with _ | s
  · have hoff := sl_readout_off hI h hit hs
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


end Facts

end SymPlGH.Paper.Section14Record
