module

public import SymPlGH.Paper.Section14RecordPlusRunsRerootTrees
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreCover

/-!
# The re-rooting of the shaded bigon on the items (Lemma 14.39(d))

The shaded bigon first re-roots the trees of its two vertices at the corners next to the bigon (`sbRerootAt`): the
record `Record.sbRr` has the program of the move, the two re-rooted trees in place of the old ones, and every item of
every reading relabelled at the keys of the two paths moved by the key bound (`relabel`). The crossings of a
re-rooted tree are those of the old tree flipped on its path (`sbRerootAt_crossData_perm`), its readout leaves those
of the old tree (`sbRerootAt_readouts_perm`). So the re-rooting is a renaming of the letters of the items
(`Record.sbRr_rerootItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## A re-rooted vertex tree -/

/-- **The crossings of a vertex tree seen from a corner**: the old crossings flipped on the path. -/
theorem sbRerootAt_crossData_perm (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) (hn : v.2.keys.Nodup) :
    (sbRerootAt g b v r').1.2.crossData.Perm (v.2.crossData.map (crossFlip b (sbRerootAt g b v r').2)) := by
  unfold sbRerootAt
  split
  · rw [map_crossFlip_of_not (by simp)]
  · next h =>
    have hp := RTree.crossData_rerootIn_perm b (g.sbCname r') v.2 (.corner (g.sbCname v.1)) (hk h) hn
    rw [RTree.sbPathKeys_eq _ _ (hk h)]
    simpa [RTree.crossData] using hp

/-- **The readout leaves of a vertex tree seen from a corner** are the old ones. -/
theorem sbRerootAt_readouts_perm (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) :
    (sbRerootAt g b v r').1.2.readoutsKND.Perm v.2.readoutsKND := by
  unfold sbRerootAt
  split
  · exact List.Perm.refl _
  · next h =>
    have hp := RTree.readoutsKND_rerootIn_perm b (g.sbCname r') v.2 (.corner (g.sbCname v.1)) (hk h)
    simpa [RTree.readoutsKND] using hp

/-- The keys of the path of a re-rooting are keys of crossings of the old tree. -/
theorem sbRerootAt_path_cross (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) :
    ∀ κ ∈ (sbRerootAt g b v r').2, κ ∈ v.2.crossData.map Prod.fst := by
  unfold sbRerootAt
  split
  · simp
  · next h =>
    intro κ hκ
    simp only at hκ
    rw [RTree.sbPathKeys_eq _ _ (hk h)] at hκ
    exact RTree.pathKeys_cross _ v.2 κ hκ

/-! ## The record -/

namespace Record

variable (r : Record) (d : ℕ)

/-- The vertex trees after the re-rooting: the two re-rooted trees in place of the old ones. -/
def sbRrTrees : List (ℕ × RTree) :=
  (r.vertexTrees.set (r.sbParts d).ix (r.sbParts d).vx.1).set (r.sbParts d).iy (r.sbParts d).vy.1

/-- The new keys of the crossings on the two paths. -/
def sbRrKeys : List ℕ := (sbPath r d).map (r.sbKeyBound + ·)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The record after the re-rooting of the shaded bigon**: the program of the move, the two vertex trees
re-rooted, every item of every reading relabelled. -/
def sbRr : Record :=
  { r.sbR d ops with
    vertexTrees := r.sbRrTrees d
    faces := r.faces.map fun f => (f.1, f.2.1.map (List.map (relabel r.sbKeyBound (r.sbRrKeys d))), f.2.2) }

theorem sbRrKeys_iff (κ : ℕ) : r.sbKeyBound + κ ∈ r.sbRrKeys d ↔ κ ∈ sbPath r d := by
  unfold sbRrKeys
  simp

theorem sbParts_vx : (r.sbParts d).vx = sbRerootAt r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := rfl

theorem sbParts_vy : (r.sbParts d).vy = sbRerootAt r.graph r.sbKeyBound
    (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := rfl

end Record

section Facts

variable {K : RecordKit} {r : Record} {d : ℕ} (hI : RunInv K r) (h : SBShape r d)
include hI h

omit hI h in
theorem count_two_false {L : List ℕ} (hL : L.Nodup) {a : ℕ} {A B : List ℕ} (hA : a ∈ A) (hB : a ∈ B)
    (hc : A.count a + B.count a ≤ L.count a) : False := by
  have h1 := List.count_pos_iff.mpr hA
  have h2 := List.count_pos_iff.mpr hB
  have h3 := List.nodup_iff_count_le_one.mp hL a
  omega

omit hI in
theorem sbX_keys_nodup' (hn : (r.trees.flatMap RTree.keys).Nodup) : (r.sbX d).keys.Nodup := by
  have hm : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
  exact flatMap_nodup_mem hn _ (List.mem_append_left _ (List.mem_map_of_mem hm))

omit hI in
theorem sbY_keys_nodup' (hn : (r.trees.flatMap RTree.keys).Nodup) : (r.sbY d).keys.Nodup := by
  have hm : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
    rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
  exact flatMap_nodup_mem hn _ (List.mem_append_left _ (List.mem_map_of_mem hm))

omit hI in
theorem sb_vx_path_keys : ∀ κ ∈ (r.sbParts d).vx.2, κ ∈ (r.sbX d).keys := by
  intro κ hκ
  rw [Record.sbParts_vx] at hκ
  exact sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX κ hκ

omit hI in
theorem sb_vy_path_keys : ∀ κ ∈ (r.sbParts d).vy.2, κ ∈ (r.sbY d).keys := by
  intro κ hκ
  rw [Record.sbParts_vy] at hκ
  exact sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootY κ hκ

/-- The keys of the tree of `x` lie on no path of `y`, and conversely. -/
theorem sb_X_off_vy : ∀ κ ∈ (r.sbX d).keys, κ ∉ (r.sbParts d).vy.2 := by
  intro κ hκ hy
  obtain ⟨hnd, -⟩ := Record.sb_old_parts hI h
  refine count_two_false hnd hκ (sb_vy_path_keys h κ hy) (A := (r.sbX d).keys) (B := (r.sbY d).keys) ?_
  · have := sb_vy_path_keys h κ hy
    simp only [List.count_append]; omega

theorem sb_Y_off_vx : ∀ κ ∈ (r.sbY d).keys, κ ∉ (r.sbParts d).vx.2 := by
  intro κ hκ hx
  obtain ⟨hnd, -⟩ := Record.sb_old_parts hI h
  refine count_two_false hnd (sb_vx_path_keys h κ hx) hκ (A := (r.sbX d).keys) (B := (r.sbY d).keys) ?_
  simp only [List.count_append]; omega

/-- The keys of the other vertex trees lie on no path. -/
theorem sb_other_off {k : ℕ} (hk : k < r.vertexTrees.length) (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy) :
    ∀ κ ∈ (r.vertexTrees.getD k (0, .equality .nil)).2.keys, κ ∉ sbPath r d := by
  intro κ hκ hS
  obtain ⟨hnd, -⟩ := Record.sb_old_parts hI h
  have hO : κ ∈ Record.sbOtherVKeys r d := by
    unfold Record.sbOtherVKeys
    refine List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨k, ?_, rfl⟩, hκ⟩
    simp [List.mem_filter, hk, h1, h2]
  rcases List.mem_append.mp hS with hS | hS
  · refine count_two_false hnd hO (sb_vx_path_keys h κ hS) (A := Record.sbOtherVKeys r d) (B := (r.sbX d).keys) ?_
    simp only [List.count_append]; omega
  · refine count_two_false hnd hO (sb_vy_path_keys h κ hS) (A := Record.sbOtherVKeys r d) (B := (r.sbY d).keys) ?_
    simp only [List.count_append]; omega

/-- The keys of the hanging trees lie on no path. -/
theorem sb_stretch_off {t : RTree} (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) :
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
  · exact hd κ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hmx, sb_vx_path_keys h κ hS⟩) κ hκ' rfl
  · exact hd κ (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hmy, sb_vy_path_keys h κ hS⟩) κ hκ' rfl

theorem sbRr_x_cross :
    (r.sbParts d).vx.1.2.crossData.Perm ((r.sbX d).crossData.map (crossFlip r.sbKeyBound (sbPath r d))) := by
  have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX (sbX_keys_nodup' h hI.keysNodup)
  rw [← Record.sbParts_vx] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left fun c hc => ?_))
  exact (crossFlip_append_of_not_mem (sb_X_off_vy hI h c.1 (RTree.key_mem_of_crossData _ c hc))).symm

theorem sbRr_y_cross :
    (r.sbParts d).vy.1.2.crossData.Perm ((r.sbY d).crossData.map (crossFlip r.sbKeyBound (sbPath r d))) := by
  have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY (sbY_keys_nodup' h hI.keysNodup)
  rw [← Record.sbParts_vy] at hp
  refine hp.trans (List.Perm.of_eq (List.map_congr_left fun c hc => ?_))
  exact (crossFlip_append_of_not_mem' (sb_Y_off_vx hI h c.1 (RTree.key_mem_of_crossData _ c hc))).symm

omit hI in
theorem sbRrTrees_getD_x : (r.sbRrTrees d).getD (r.sbParts d).ix (0, .equality .nil) = (r.sbParts d).vx.1 := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt), List.getElem_set_self]

omit hI in
theorem sbRrTrees_getD_y : (r.sbRrTrees d).getD (r.sbParts d).iy (0, .equality .nil) = (r.sbParts d).vy.1 := by
  unfold Record.sbRrTrees
  rw [List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]

omit hI in
theorem sbRrTrees_getD_other {k : ℕ} (h1 : k ≠ (r.sbParts d).ix) (h2 : k ≠ (r.sbParts d).iy) :
    (r.sbRrTrees d).getD k (0, .equality .nil) = r.vertexTrees.getD k (0, .equality .nil) := by
  unfold Record.sbRrTrees
  rw [list_getD_set_ne _ _ _ (Ne.symm h2), list_getD_set_ne _ _ _ (Ne.symm h1)]

omit hI h in
theorem sbRrTrees_length : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]

/-- The other vertex trees, in order. -/
abbrev sbOthersV (r : Record) (d : ℕ) : List (ℕ × RTree) :=
  ((List.range r.vertexTrees.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
    fun k => r.vertexTrees.getD k (0, .equality .nil)

theorem sbRr_vcross {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    ((r.sbRr d ops).vertexTrees.flatMap fun v => v.2.crossData).Perm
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
    exact sbRrTrees_getD_other h hk.2.1 hk.2.2
  rw [ho, sbRrTrees_getD_x h, sbRrTrees_getD_y h] at hv'
  refine hv'.trans (List.Perm.trans ?_ (hv.map _).symm)
  rw [List.map_append, List.map_append]
  refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.append (sbRr_x_cross hI h) (sbRr_y_cross hI h))
  rw [List.map_flatMap]
  refine List.flatMap_congr fun v hv => (map_crossFlip_of_not fun c hc => ?_).symm
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
  exact sb_other_off hI h hk.1 hk.2.1 hk.2.2 c.1 (RTree.key_mem_of_crossData _ c hc)

theorem sbRr_vread {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    ((r.sbRr d ops).vertexTrees.flatMap fun v => v.2.readoutsKND).Perm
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
    exact sbRrTrees_getD_other h hk.2.1 hk.2.2
  rw [ho, sbRrTrees_getD_x h, sbRrTrees_getD_y h] at hv'
  refine hv'.trans (List.Perm.trans ?_ hv.symm)
  refine List.Perm.append (List.Perm.refl _) (List.Perm.append ?_ ?_)
  · rw [Record.sbParts_vx]; exact sbRerootAt_readouts_perm _ _ _ _ h.rootX
  · rw [Record.sbParts_vy]; exact sbRerootAt_readouts_perm _ _ _ _ h.rootY

/-- **The re-rooting of the shaded bigon is a renaming of the letters of the items.** -/
theorem Record.sbRr_rerootItems {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) :
    Record.RerootItems r.sbKeyBound (r.sbRrKeys d) (r.sbR d ops) (r.sbRr d ops) := by
  refine Record.rerootItems_of_trees (S := sbPath r d) rfl rfl rfl rfl (Record.sbRrKeys_iff r d) ?_ ?_ ?_ ?_ ?_ ?_
  · intro κ hκ
    have hmx : r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.ix_lt]; exact List.getElem_mem _
    have hmy : r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) ∈ r.vertexTrees := by
      rw [List.getD_eq_getElem _ _ h.iy_lt]; exact List.getElem_mem _
    have hsub : ∀ v ∈ r.vertexTrees, ∀ x ∈ v.2.crossData.map Prod.fst,
        x ∈ ((r.sbR d ops).trees.flatMap RTree.crossData).map Prod.fst := by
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
  · show ((r.sbRr d ops).vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.crossData |>.Perm (((r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.crossData).map (crossFlip r.sbKeyBound (sbPath r d)))
    rw [List.flatMap_append, List.flatMap_append, List.map_append, List.flatMap_map, List.flatMap_map]
    refine List.Perm.append (sbRr_vcross hI h ops) (List.Perm.of_eq ?_)
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t ht => (map_crossFlip_of_not fun c hc => ?_).symm
    exact sb_stretch_off hI h ht c.1 (RTree.key_mem_of_crossData _ c hc)
  · show ((r.sbRr d ops).vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap
        RTree.readoutsKND |>.Perm
        ((r.vertexTrees.map Prod.snd ++ r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.readoutsKND)
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    exact List.Perm.append (sbRr_vread hI h ops) (List.Perm.refl _)

end Facts

end SymPlGH.Paper.Section14Record
