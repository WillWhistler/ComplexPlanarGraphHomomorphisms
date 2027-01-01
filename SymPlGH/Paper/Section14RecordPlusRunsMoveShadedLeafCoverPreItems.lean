module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems

/-!
# The crossings and readout leaves before the normal forms of the shaded doubled leaf (proof of Lemma 14.23)

The tree at an end of the bigon before its normal form holds the crossings and readout leaves of the re-rooted tree
and of the graft, at a closed end as at the other (`Record.slTx_crossT`, `Record.slTx_reads`). So every crossing of
the record before the move is, flipped at the keys of the two paths, a crossing of the trees before the normal forms
(`Record.sl_cross_pre`), and every readout leaf a readout leaf of them (`Record.sl_reads_pre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

theorem closedWith_crossT_mem (t g : RTree) (x : ℕ × ℕ × Bool) :
    x ∈ (closedWith t g).crossT ↔ x ∈ t.crossT ∨ x ∈ g.crossT := by
  simp [closedWith, RTree.crossT, RForest.crossT]

theorem closedWith_reads_mem (t g : RTree) (x : ℕ × ℕ × ℕ) :
    x ∈ (closedWith t g).readoutsKND ↔ x ∈ t.readoutsKND ∨ x ∈ g.readoutsKND := by
  simp [closedWith, RTree.readoutsKND, RForest.readoutsKND]

namespace Record

variable {r : Record} {d : ℕ}

section Ends

variable (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hcnt

theorem slTx_crossT {x : ℕ × ℕ × Bool} (h : x ∈ (r.sbParts d).vx.1.2.crossT ∨ x ∈ (r.sbParts d).xg.crossT) :
    x ∈ (r.slTx d).crossT := by
  unfold Record.slTx
  split
  · exact (closedWith_crossT_mem _ _ _).mpr h
  · rename_i hc
    refine (RTree.mem_crossT_substCorner _ _ _ _).mpr (h.imp id fun h' => ⟨?_, h'⟩)
    exact List.count_pos_iff.mp (by rw [hcnt.1 (by simpa using hc)]; omega)

theorem slTy_crossT {x : ℕ × ℕ × Bool} (h : x ∈ (r.sbParts d).vy.1.2.crossT ∨ x ∈ (r.sbParts d).yg.crossT) :
    x ∈ (r.slTy d).crossT := by
  unfold Record.slTy
  split
  · exact (closedWith_crossT_mem _ _ _).mpr h
  · rename_i hc
    refine (RTree.mem_crossT_substCorner _ _ _ _).mpr (h.imp id fun h' => ⟨?_, h'⟩)
    exact List.count_pos_iff.mp (by rw [hcnt.2 (by simpa using hc)]; omega)

theorem slTx_reads {x : ℕ × ℕ × ℕ} (h : x ∈ (r.sbParts d).vx.1.2.readoutsKND ∨ x ∈ (r.sbParts d).xg.readoutsKND) :
    x ∈ (r.slTx d).readoutsKND := by
  unfold Record.slTx
  split
  · exact (closedWith_reads_mem _ _ _).mpr h
  · rename_i hc
    refine (RTree.mem_readouts_substCorner _ _ _ _).mpr (h.imp id fun h' => ⟨?_, h'⟩)
    exact List.count_pos_iff.mp (by rw [hcnt.1 (by simpa using hc)]; omega)

theorem slTy_reads {x : ℕ × ℕ × ℕ} (h : x ∈ (r.sbParts d).vy.1.2.readoutsKND ∨ x ∈ (r.sbParts d).yg.readoutsKND) :
    x ∈ (r.slTy d).readoutsKND := by
  unfold Record.slTy
  split
  · exact (closedWith_reads_mem _ _ _).mpr h
  · rename_i hc
    refine (RTree.mem_readouts_substCorner _ _ _ _).mpr (h.imp id fun h' => ⟨?_, h'⟩)
    exact List.count_pos_iff.mp (by rw [hcnt.2 (by simpa using hc)]; omega)

end Ends

variable {K : RecordKit} (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include h

theorem slTx_mem_pre : r.slTx d ∈ r.slPreTrees d :=
  List.getElem_mem (slTreesWith_ix_lt h _ _) |> fun hm => by
    rw [slTreesWith_getElem_x h _ _ (slTreesWith_ix_lt h _ _)] at hm; exact hm

theorem slTy_mem_pre : r.slTy d ∈ r.slPreTrees d :=
  List.getElem_mem (slTreesWith_iy_lt h _ _) |> fun hm => by
    rw [slTreesWith_getElem_y h _ _ (slTreesWith_iy_lt h _ _)] at hm; exact hm

/-- The keys of the two paths are keys of the trees of `x` and `y`. -/
theorem sl_path_keys : ∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys := by
  intro κ hκ
  rcases List.mem_append.mp hκ with hκ | hκ
  · exact .inl (sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX κ hκ)
  · exact .inr (sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootY κ hκ)

omit h in
theorem sl_other_pre {k : ℕ} (hk : k < r.vertexTrees.length) (hkx : k ≠ (r.sbParts d).ix)
    (hky : k ≠ (r.sbParts d).iy) : r.vertexTrees[k].2 ∈ r.slPreTrees d := by
  unfold slPreTrees sbTreesWith
  refine List.mem_append_left _ (List.mem_map.mpr ⟨r.vertexTrees[k], ?_, rfl⟩)
  have : ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slTx d)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, r.slTy d))[k]? = some r.vertexTrees[k] := by
    rw [List.getElem?_set_ne (Ne.symm hky), List.getElem?_set_ne (Ne.symm hkx), List.getElem?_eq_getElem hk]
  exact List.mem_of_getElem? this

omit h in
theorem sl_hang_pre {st : ℕ × List (Bool × RTree)} (hst : st ∈ r.stretches) (hkeep : ubKeep r.graph d st.1 = true)
    {g : Bool × RTree} (hg : g ∈ st.2) : g.2 ∈ r.slPreTrees d := by
  unfold slPreTrees sbTreesWith
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, hkeep⟩,
    List.mem_map.mpr ⟨g, hg, rfl⟩⟩)

include hcnt

/-- **Every crossing before the move is, flipped at the keys of the two paths, a crossing before the normal
forms.** -/
theorem sl_cross_pre (hI : RunInv K r) : ∀ c ∈ r.trees.flatMap RTree.crossT,
    crossFlip r.sbKeyBound ((r.sbParts d).vx.2 ++ (r.sbParts d).vy.2) c ∈ (r.slPreTrees d).flatMap RTree.crossT := by
  obtain ⟨hnd, -⟩ := sl_old_parts hI h
  set S := (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2
  set b := r.sbKeyBound
  have mem : ∀ {u : RTree} {c : ℕ × ℕ × Bool}, u ∈ r.slPreTrees d → c ∈ u.crossT →
      c ∈ (r.slPreTrees d).flatMap RTree.crossT := fun hu h' => List.mem_flatMap.mpr ⟨_, hu, h'⟩
  have hO : ∀ κ, κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ ∉ S := by
    intro κ hκ hS
    have hn := List.nodup_iff_count_le_one.mp hnd κ
    have h1 : 0 < (sbOtherVKeys r d ++ sbOtherSKeys r d ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ := List.count_pos_iff.mpr hκ
    have h2 : 0 < ((r.sbX d).keys ++ (r.sbY d).keys).count κ := by
      rcases sl_path_keys h κ hS with h' | h' <;> simp [List.count_pos_iff, h']
    simp only [List.count_append] at hn h1 h2
    omega
  have hXY : ∀ κ ∈ (r.sbX d).keys, κ ∉ (r.sbY d).keys := by
    intro κ h₁ h₂
    have hn := List.nodup_iff_count_le_one.mp hnd κ
    have := List.count_pos_iff.mpr h₁
    have := List.count_pos_iff.mpr h₂
    simp only [List.count_append] at hn
    omega
  have hXn : (r.sbX d).keys.Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun κ => ?_
    have hn := List.nodup_iff_count_le_one.mp hnd κ
    simp only [List.count_append] at hn
    omega
  have hYn : (r.sbY d).keys.Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun κ => ?_
    have hn := List.nodup_iff_count_le_one.mp hnd κ
    simp only [List.count_append] at hn
    omega
  have hvyY : ∀ κ ∈ (r.sbParts d).vy.2, κ ∈ (r.sbY d).keys := sbRerootAt_path r.graph b _ _ h.rootY
  have hvxX : ∀ κ ∈ (r.sbParts d).vx.2, κ ∈ (r.sbX d).keys := sbRerootAt_path r.graph b _ _ h.rootX
  intro c hc
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  have hck := RTree.crossT_keys t c hct
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨st, hst, g, hg, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    by_cases hkx : k = (r.sbParts d).ix
    · subst hkx
      have e : r.vertexTrees[(r.sbParts d).ix] = r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct hck
      have hnot : c.1 ∉ (r.sbParts d).vy.2 := fun hm => hXY c.1 hck (hvyY c.1 hm)
      rw [crossFlip_append_of_not_mem hnot]
      exact mem (slTx_mem_pre h) (slTx_crossT hcnt (.inl (sbRerootAt_cross r.graph b _ _ h.rootX hXn hct)))
    by_cases hky : k = (r.sbParts d).iy
    · subst hky
      have e : r.vertexTrees[(r.sbParts d).iy] = r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct hck
      have hnot : c.1 ∉ (r.sbParts d).vx.2 := fun hm => hXY c.1 (hvxX c.1 hm) hck
      rw [crossFlip_append_of_not_mem' hnot]
      exact mem (slTy_mem_pre h) (slTy_crossT hcnt (.inl (sbRerootAt_cross r.graph b _ _ h.rootY hYn hct)))
    · have hmem : c.1 ∈ sbOtherVKeys r d := by
        unfold sbOtherVKeys
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
        · simp [List.mem_filter, hk, hkx, hky]
        · rw [List.getD_eq_getElem _ _ hk]; exact hck
      rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
      exact mem (sl_other_pre hk hkx hky) hct
  · by_cases hkeep : ubKeep r.graph d st.1 = true
    · have hmem : c.1 ∈ sbOtherSKeys r d := by
        unfold sbOtherSKeys
        exact List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, hkeep⟩, List.mem_flatMap.mpr ⟨g, hg, hck⟩⟩
      rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
      exact mem (sl_hang_pre hst hkeep hg) hct
    · have hgJI : g ∈ (r.sbParts d).J ++ (r.sbParts d).I := h.removed.subset
        (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, by simpa using hkeep⟩, hg⟩)
      cases hside : g.1
      · have hmem : c.1 ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
          List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hgJI, by simp [hside]⟩, hck⟩
        rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
        exact mem (slTx_mem_pre h) (slTx_crossT hcnt (.inr ((xgR_left hgJI hside).1 c hct)))
      · have hmem : c.1 ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
          List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hgJI, by simp [hside]⟩, hck⟩
        rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
        exact mem (slTy_mem_pre h) (slTy_crossT hcnt (.inr ((ygR_right _ _ _ hgJI hside).1 c hct)))

/-- **Every readout leaf before the move is a readout leaf before the normal forms.** -/
theorem sl_reads_pre : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c ∈ (r.slPreTrees d).flatMap RTree.readoutsKND := by
  set b := r.sbKeyBound
  intro c hc
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  have mem : ∀ {u : RTree}, u ∈ r.slPreTrees d → c ∈ u.readoutsKND → c ∈ (r.slPreTrees d).flatMap RTree.readoutsKND :=
    fun hu h' => List.mem_flatMap.mpr ⟨_, hu, h'⟩
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨st, hst, g, hg, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    by_cases hkx : k = (r.sbParts d).ix
    · subst hkx
      have e : r.vertexTrees[(r.sbParts d).ix] = r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct
      exact mem (slTx_mem_pre h) (slTx_reads hcnt (.inl (sbRerootAt_reads r.graph b _ _ h.rootX hct)))
    by_cases hky : k = (r.sbParts d).iy
    · subst hky
      have e : r.vertexTrees[(r.sbParts d).iy] = r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct
      exact mem (slTy_mem_pre h) (slTy_reads hcnt (.inl (sbRerootAt_reads r.graph b _ _ h.rootY hct)))
    · exact mem (sl_other_pre hk hkx hky) hct
  · by_cases hkeep : ubKeep r.graph d st.1 = true
    · exact mem (sl_hang_pre hst hkeep hg) hct
    · have hgJI : g ∈ (r.sbParts d).J ++ (r.sbParts d).I := h.removed.subset
        (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, by simpa using hkeep⟩, hg⟩)
      cases hside : g.1
      · exact mem (slTx_mem_pre h) (slTx_reads hcnt (.inr ((xgR_left hgJI hside).2 c hct)))
      · exact mem (slTy_mem_pre h) (slTy_reads hcnt (.inr ((ygR_right _ _ _ hgJI hside).2 c hct)))

end Record

end SymPlGH.Paper.Section14Record
