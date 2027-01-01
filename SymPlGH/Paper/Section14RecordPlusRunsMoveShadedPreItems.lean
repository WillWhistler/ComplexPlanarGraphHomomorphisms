module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedNormRun
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTreeData
public import SymPlGH.Paper.Section14RecordMoveM2FacesPath
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab

/-!
# The crossings and readout leaves before the normal forms of the shaded bigon (proof of Lemma 14.23)

A tree in place of a corner leaf adds its crossings and readout leaves (`RTree.mem_crossT_substCorner`,
`RTree.mem_readouts_substCorner`); re-rooting at a corner leaf moves the crossings on the path to the keys `b + key`
with the passage inverted (`RTree.crossData_rerootIn_perm`, along the path `sbPathKeys`, which is `pathKeys` when the
corner leaf is in the tree). The graft at `P_x` holds the trees of the left side of `J I`, the graft at `Q_y` those of
the right side. So every crossing of the record before the move is, flipped at the keys of the two paths, a crossing
of the trees before the normal forms (`Record.sb_cross_pre`), and every readout leaf a readout leaf of them
(`Record.sb_reads_pre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Trees -/

mutual
theorem RTree.crossData_eq_crossT : ∀ t : RTree, t.crossData = t.crossT
  | .equality cs => RForest.crossData_eq_crossT cs
  | .crossing key p inv c => by simp only [RTree.crossData, RTree.crossT, RTree.crossData_eq_crossT c]
  | .readout _ _ _ _ => rfl
  | .corner _ => rfl

theorem RForest.crossData_eq_crossT : ∀ cs : RForest, cs.crossData = cs.crossT
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.crossData, RForest.crossT, RTree.crossData_eq_crossT t, RForest.crossData_eq_crossT rest]
end

mutual
theorem RTree.sbPathKeys_eq (k : ℕ) : ∀ t : RTree, k ∈ t.cornerNames → t.sbPathKeys k = t.pathKeys k
  | .equality cs, h => RForest.sbPathKeys_eq k cs h
  | .crossing key p inv c, h => by
    have h' : k ∈ c.cornerNames := h
    simp only [RTree.sbPathKeys, RTree.pathKeys, h', ↓reduceIte, RTree.sbPathKeys_eq k c h']
  | .readout _ _ _ _, _ => rfl
  | .corner _, _ => rfl

theorem RForest.sbPathKeys_eq (k : ℕ) : ∀ cs : RForest, k ∈ cs.cornerNames → cs.sbPathKeys k = cs.pathKeys k
  | .nil, h => by simp [RForest.cornerNames] at h
  | .cons t rest, h => by
    simp only [RForest.sbPathKeys, RForest.pathKeys]
    split
    · next ht => exact RTree.sbPathKeys_eq k t ht
    · next ht =>
      have h' : k ∈ rest.cornerNames := by
        simp only [RForest.cornerNames, List.mem_append] at h
        exact h.resolve_left ht
      exact RForest.sbPathKeys_eq k rest h'
end

mutual
theorem RTree.mem_crossT_substCorner (k : ℕ) (s : RTree) : ∀ (t : RTree) (x : ℕ × ℕ × Bool),
    x ∈ (RTree.sbSubstCorner k s t).crossT ↔ x ∈ t.crossT ∨ (k ∈ t.cornerNames ∧ x ∈ s.crossT)
  | .equality cs, x => RForest.mem_crossT_substCorner k s cs x
  | .crossing key p inv c, x => by
    simp only [RTree.sbSubstCorner, RTree.crossT, List.mem_cons, RTree.cornerNames,
      RTree.mem_crossT_substCorner k s c x]
    tauto
  | .readout _ _ _ _, x => by simp [RTree.sbSubstCorner, RTree.crossT, RTree.cornerNames]
  | .corner c, x => by
    simp only [RTree.sbSubstCorner, RTree.cornerNames, List.mem_singleton]
    split
    · next h => subst h; simp [RTree.crossT]
    · next h => simp [RTree.crossT, Ne.symm h]

theorem RForest.mem_crossT_substCorner (k : ℕ) (s : RTree) : ∀ (cs : RForest) (x : ℕ × ℕ × Bool),
    x ∈ (cs.sbSubstCorner k s).crossT ↔ x ∈ cs.crossT ∨ (k ∈ cs.cornerNames ∧ x ∈ s.crossT)
  | .nil, x => by simp [RForest.sbSubstCorner, RForest.crossT, RForest.cornerNames]
  | .cons t rest, x => by
    simp only [RForest.sbSubstCorner, RForest.crossT, RForest.cornerNames, List.mem_append,
      RTree.mem_crossT_substCorner k s t x, RForest.mem_crossT_substCorner k s rest x]
    tauto
end

mutual
theorem RTree.mem_readouts_substCorner (k : ℕ) (s : RTree) : ∀ (t : RTree) (x : ℕ × ℕ × ℕ),
    x ∈ (RTree.sbSubstCorner k s t).readoutsKND ↔ x ∈ t.readoutsKND ∨ (k ∈ t.cornerNames ∧ x ∈ s.readoutsKND)
  | .equality cs, x => RForest.mem_readouts_substCorner k s cs x
  | .crossing key p inv c, x => by
    simp only [RTree.sbSubstCorner, RTree.readoutsKND, RTree.cornerNames, RTree.mem_readouts_substCorner k s c x]
  | .readout _ _ _ _, x => by simp [RTree.sbSubstCorner, RTree.readoutsKND, RTree.cornerNames]
  | .corner c, x => by
    simp only [RTree.sbSubstCorner, RTree.cornerNames, List.mem_singleton]
    split
    · next h => subst h; simp [RTree.readoutsKND]
    · next h => simp [RTree.readoutsKND, Ne.symm h]

theorem RForest.mem_readouts_substCorner (k : ℕ) (s : RTree) : ∀ (cs : RForest) (x : ℕ × ℕ × ℕ),
    x ∈ (cs.sbSubstCorner k s).readoutsKND ↔ x ∈ cs.readoutsKND ∨ (k ∈ cs.cornerNames ∧ x ∈ s.readoutsKND)
  | .nil, x => by simp [RForest.sbSubstCorner, RForest.readoutsKND, RForest.cornerNames]
  | .cons t rest, x => by
    simp only [RForest.sbSubstCorner, RForest.readoutsKND, RForest.cornerNames, List.mem_append,
      RTree.mem_readouts_substCorner k s t x, RForest.mem_readouts_substCorner k s rest x]
    tauto
end

theorem RForest.crossT_ofListS : ∀ ts : List RTree, (RForest.ofListS ts).crossT = ts.flatMap RTree.crossT
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.crossT, RForest.crossT_ofListS ts]

theorem RForest.readoutsKND_ofListS : ∀ ts : List RTree,
    (RForest.ofListS ts).readoutsKND = ts.flatMap RTree.readoutsKND
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.readoutsKND, RForest.readoutsKND_ofListS ts]

/-- **The graft at `P_x` holds the trees of the left side.** -/
theorem xgR_left {key : ℕ} {p : Option ℕ} {fs : List (Bool × RTree)} {g : Bool × RTree} (hg : g ∈ fs)
    (hl : g.1 = false) :
    (∀ x ∈ g.2.crossT, x ∈ (xgR key p fs).crossT) ∧ ∀ x ∈ g.2.readoutsKND, x ∈ (xgR key p fs).readoutsKND := by
  have hm : g.2 ∈ (fs.filter fun f => !f.1).map Prod.snd := List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hl]⟩, rfl⟩
  constructor
  · intro x hx
    have : x ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).crossT := by
      rw [RForest.crossT_ofListS]; exact List.mem_flatMap.mpr ⟨g.2, hm, hx⟩
    cases p <;> simp only [xgR, RTree.crossT, List.mem_cons] <;> tauto
  · intro x hx
    have : x ∈ (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)).readoutsKND := by
      rw [RForest.readoutsKND_ofListS]; exact List.mem_flatMap.mpr ⟨g.2, hm, hx⟩
    cases p <;> simpa only [xgR, RTree.readoutsKND] using this

/-- **The graft at `Q_y` holds the trees of the right side.** -/
theorem ygR_right : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)) {g : Bool × RTree},
    g ∈ fs → g.1 = true →
    (∀ x ∈ g.2.crossT, x ∈ (ygR fs ks ns).crossT) ∧ ∀ x ∈ g.2.readoutsKND, x ∈ (ygR fs ks ns).readoutsKND
  | [], _, _, g, hg, _ => absurd hg List.not_mem_nil
  | f :: fs, ks, ns, g, hg, hr => by
    rcases List.mem_cons.mp hg with rfl | hg
    · simp only [ygR, hr, ↓reduceIte, RTree.crossT, RForest.crossT, RTree.readoutsKND, RForest.readoutsKND,
        List.mem_append]
      exact ⟨fun x hx => .inl hx, fun x hx => .inl hx⟩
    · have ih : ∀ ks ns, (∀ x ∈ g.2.crossT, x ∈ (ygR fs ks ns).crossT) ∧
          ∀ x ∈ g.2.readoutsKND, x ∈ (ygR fs ks ns).readoutsKND := fun ks ns => ygR_right fs ks ns hg hr
      unfold ygR
      split
      · simp only [RTree.crossT, RForest.crossT, RTree.readoutsKND, RForest.readoutsKND, List.mem_append,
          List.append_nil]
        exact ⟨fun x hx => .inr ((ih ks ns).1 x hx), fun x hx => .inr ((ih ks ns).2 x hx)⟩
      · split
        · simp only [RTree.crossT, RTree.readoutsKND, List.mem_cons]
          exact ⟨fun x hx => .inr ((ih _ _).1 x hx), fun x hx => (ih _ _).2 x hx⟩
        · exact ih _ _

theorem crossFlip_append_of_not_mem {b : ℕ} {S T : List ℕ} {c : ℕ × ℕ × Bool} (h : c.1 ∉ T) :
    crossFlip b (S ++ T) c = crossFlip b S c := by
  unfold crossFlip; simp [h]

theorem crossFlip_append_of_not_mem' {b : ℕ} {S T : List ℕ} {c : ℕ × ℕ × Bool} (h : c.1 ∉ S) :
    crossFlip b (S ++ T) c = crossFlip b T c := by
  unfold crossFlip; simp [h]

theorem crossFlip_of_not_mem {b : ℕ} {S : List ℕ} {c : ℕ × ℕ × Bool} (h : c.1 ∉ S) : crossFlip b S c = c := by
  unfold crossFlip; simp [h]

/-- **A crossing of a re-rooted tree**: the old crossing flipped at the keys of the path. -/
theorem sbRerootAt_cross (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) (hn : v.2.keys.Nodup) {c : ℕ × ℕ × Bool}
    (hc : c ∈ v.2.crossT) : crossFlip b (sbRerootAt g b v r').2 c ∈ (sbRerootAt g b v r').1.2.crossT := by
  unfold sbRerootAt
  split
  · simpa [crossFlip] using hc
  · next h =>
    have hp := RTree.crossData_rerootIn_perm b (g.sbCname r') v.2 (.corner (g.sbCname v.1)) (hk h) hn
    rw [RTree.crossData_eq_crossT, RTree.crossData_eq_crossT] at hp
    rw [RTree.sbPathKeys_eq _ _ (hk h)]
    refine hp.symm.subset (List.mem_append_right _ (List.mem_map_of_mem ?_))
    rw [RTree.crossData_eq_crossT]; exact hc

theorem sbRerootAt_reads (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) {c : ℕ × ℕ × ℕ}
    (hc : c ∈ v.2.readoutsKND) : c ∈ (sbRerootAt g b v r').1.2.readoutsKND := by
  unfold sbRerootAt
  split
  · exact hc
  · next h =>
    have hp := RTree.readoutsKND_rerootIn_perm b (g.sbCname r') v.2 (.corner (g.sbCname v.1)) (hk h)
    exact hp.symm.subset (List.mem_append_right _ hc)

theorem sbRerootAt_path (g : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → g.sbCname r' ∈ v.2.cornerNames) : ∀ κ ∈ (sbRerootAt g b v r').2, κ ∈ v.2.keys := by
  unfold sbRerootAt
  split
  · simp
  · next h =>
    intro κ hκ
    simp only at hκ
    rw [RTree.sbPathKeys_eq _ _ (hk h)] at hκ
    have := RTree.pathKeys_cross _ v.2 κ hκ
    rw [RTree.crossData_eq_crossT] at this
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp this
    exact RTree.crossT_keys v.2 c hc

/-! ## The record -/

namespace Record

variable {r : Record} {d : ℕ} {K : RecordKit} (h : SBShape r d)
include h

omit h in
theorem sb_mem_pre {t : RTree} (ht : t ∈ r.sbPreTrees d) {c : ℕ × ℕ × Bool} (hc : c ∈ t.crossT) :
    c ∈ (r.sbPreTrees d).flatMap RTree.crossT := List.mem_flatMap.mpr ⟨t, ht, hc⟩

theorem sbTx_mem_pre : r.sbTx d ∈ r.sbPreTrees d := by
  have := sbTreesWith_get_x h (r.sbTx d) (r.sbTy d)
  exact List.mem_of_getElem? this

theorem sbTy_mem_pre : r.sbTy d ∈ r.sbPreTrees d := by
  have := sbTreesWith_get_y h (r.sbTx d) (r.sbTy d)
  exact List.mem_of_getElem? this

/-- The keys of the two paths are keys of the trees of `x` and `y`. -/
theorem sb_path_keys : ∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys := by
  intro κ hκ
  rcases List.mem_append.mp hκ with hκ | hκ
  · exact .inl (sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootX κ hκ)
  · exact .inr (sbRerootAt_path r.graph r.sbKeyBound _ _ h.rootY κ hκ)

/-- **Every crossing before the move is, flipped at the keys of the two paths, a crossing before the normal
forms.** -/
theorem sb_cross_pre (hI : RunInv K r) : ∀ c ∈ r.trees.flatMap RTree.crossT,
    crossFlip r.sbKeyBound ((r.sbParts d).vx.2 ++ (r.sbParts d).vy.2) c ∈ (r.sbPreTrees d).flatMap RTree.crossT := by
  obtain ⟨hnd, -⟩ := sb_old_parts hI h
  set S := (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2
  set b := r.sbKeyBound
  have hO : ∀ κ, κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ ∉ S := by
    intro κ hκ hS
    have hn := List.nodup_iff_count_le_one.mp hnd κ
    have h1 : 0 < (sbOtherVKeys r d ++ sbOtherSKeys r d ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ := List.count_pos_iff.mpr hκ
    have h2 : 0 < ((r.sbX d).keys ++ (r.sbY d).keys).count κ := by
      rcases sb_path_keys h κ hS with h' | h' <;> simp [List.count_pos_iff, h']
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
      refine sb_mem_pre (sbTx_mem_pre h) ((RTree.mem_crossT_substCorner _ _ _ _).mpr (.inl ?_))
      exact sbRerootAt_cross r.graph b _ _ h.rootX hXn hct
    by_cases hky : k = (r.sbParts d).iy
    · subst hky
      have e : r.vertexTrees[(r.sbParts d).iy] = r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct hck
      have hnot : c.1 ∉ (r.sbParts d).vx.2 := fun hm => hXY c.1 (hvxX c.1 hm) hck
      rw [crossFlip_append_of_not_mem' hnot]
      refine sb_mem_pre (sbTy_mem_pre h) ((RTree.mem_crossT_substCorner _ _ _ _).mpr (.inl ?_))
      exact sbRerootAt_cross r.graph b _ _ h.rootY hYn hct
    · have hmem : c.1 ∈ sbOtherVKeys r d := by
        unfold sbOtherVKeys
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
        · simp [List.mem_filter, hk, hkx, hky]
        · rw [List.getD_eq_getElem _ _ hk]; exact hck
      rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
      refine sb_mem_pre ?_ hct
      unfold sbPreTrees sbTreesWith
      refine List.mem_append_left _ (List.mem_map.mpr ⟨r.vertexTrees[k], ?_, rfl⟩)
      have : ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.sbTx d)).set (r.sbParts d).iy
          ((r.sbParts d).vy.1.1, r.sbTy d))[k]? = some r.vertexTrees[k] := by
        rw [List.getElem?_set_ne (Ne.symm hky), List.getElem?_set_ne (Ne.symm hkx), List.getElem?_eq_getElem hk]
      exact List.mem_of_getElem? this
  · by_cases hkeep : ubKeep r.graph d st.1 = true
    · have hmem : c.1 ∈ sbOtherSKeys r d := by
        unfold sbOtherSKeys
        exact List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, hkeep⟩, List.mem_flatMap.mpr ⟨g, hg, hck⟩⟩
      rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
      refine sb_mem_pre ?_ hct
      unfold sbPreTrees sbTreesWith
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, hkeep⟩,
        List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
    · have hgJI : g ∈ (r.sbParts d).J ++ (r.sbParts d).I := h.removed.subset
        (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, by simpa using hkeep⟩, hg⟩)
      cases hside : g.1
      · have hmem : c.1 ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
          List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hgJI, by simp [hside]⟩, hck⟩
        rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
        refine sb_mem_pre (sbTx_mem_pre h) ((RTree.mem_crossT_substCorner _ _ _ _).mpr (.inr ⟨?_, ?_⟩))
        · exact List.count_pos_iff.mp (by rw [h.cornerP]; omega)
        · exact (xgR_left hgJI hside).1 c hct
      · have hmem : c.1 ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) :=
          List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hgJI, by simp [hside]⟩, hck⟩
        rw [crossFlip_of_not_mem (hO _ (by simp [hmem]))]
        refine sb_mem_pre (sbTy_mem_pre h) ((RTree.mem_crossT_substCorner _ _ _ _).mpr (.inr ⟨?_, ?_⟩))
        · exact List.count_pos_iff.mp (by rw [h.cornerQ]; omega)
        · exact (ygR_right _ _ _ hgJI hside).1 c hct

/-- **Every readout leaf before the move is a readout leaf before the normal forms.** -/
theorem sb_reads_pre : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND := by
  set b := r.sbKeyBound
  intro c hc
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  have mem : ∀ {u : RTree}, u ∈ r.sbPreTrees d → c ∈ u.readoutsKND → c ∈ (r.sbPreTrees d).flatMap RTree.readoutsKND :=
    fun hu h' => List.mem_flatMap.mpr ⟨_, hu, h'⟩
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, rfl⟩ | ⟨st, hst, g, hg, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    by_cases hkx : k = (r.sbParts d).ix
    · subst hkx
      have e : r.vertexTrees[(r.sbParts d).ix] = r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct
      exact mem (sbTx_mem_pre h) ((RTree.mem_readouts_substCorner _ _ _ _).mpr
        (.inl (sbRerootAt_reads r.graph b _ _ h.rootX hct)))
    by_cases hky : k = (r.sbParts d).iy
    · subst hky
      have e : r.vertexTrees[(r.sbParts d).iy] = r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil) := by
        rw [List.getD_eq_getElem]
      rw [e] at hct
      exact mem (sbTy_mem_pre h) ((RTree.mem_readouts_substCorner _ _ _ _).mpr
        (.inl (sbRerootAt_reads r.graph b _ _ h.rootY hct)))
    · refine mem ?_ hct
      unfold sbPreTrees sbTreesWith
      refine List.mem_append_left _ (List.mem_map.mpr ⟨r.vertexTrees[k], ?_, rfl⟩)
      have : ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.sbTx d)).set (r.sbParts d).iy
          ((r.sbParts d).vy.1.1, r.sbTy d))[k]? = some r.vertexTrees[k] := by
        rw [List.getElem?_set_ne (Ne.symm hky), List.getElem?_set_ne (Ne.symm hkx), List.getElem?_eq_getElem hk]
      exact List.mem_of_getElem? this
  · by_cases hkeep : ubKeep r.graph d st.1 = true
    · refine mem ?_ hct
      unfold sbPreTrees sbTreesWith
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, hkeep⟩,
        List.mem_map.mpr ⟨g, hg, rfl⟩⟩)
    · have hgJI : g ∈ (r.sbParts d).J ++ (r.sbParts d).I := h.removed.subset
        (List.mem_flatMap.mpr ⟨st, List.mem_filter.mpr ⟨hst, by simpa using hkeep⟩, hg⟩)
      cases hside : g.1
      · refine mem (sbTx_mem_pre h) ((RTree.mem_readouts_substCorner _ _ _ _).mpr (.inr ⟨?_, ?_⟩))
        · exact List.count_pos_iff.mp (by rw [h.cornerP]; omega)
        · exact (xgR_left hgJI hside).2 c hct
      · refine mem (sbTy_mem_pre h) ((RTree.mem_readouts_substCorner _ _ _ _).mpr (.inr ⟨?_, ?_⟩))
        · exact List.count_pos_iff.mp (by rw [h.cornerQ]; omega)
        · exact (ygR_right _ _ _ hgJI hside).2 c hct

end Record

end SymPlGH.Paper.Section14Record
