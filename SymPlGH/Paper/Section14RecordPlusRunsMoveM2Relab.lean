module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveTreeData
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRerootItems
public import SymPlGH.Paper.Section14RecordMoveM2InvRun

/-!
# The re-rooting of the contraction on the items (Lemma 14.8, Lemma 14.39(d))

The contraction first re-roots the trees of the two neighbours `x` (at `ra`) and `x'` (at `R (L z)`) below the key
bound `B` (`Record.m2Relab`): their trees become `m2Tx`, `m2Tx'`, and every item of every reading is relabelled. This
is a renaming of the letters of the items (`Record.RerootItems`): the crossings on the two paths go to the keys
`B + key` with the inverse passage, everything else keeps its key (`m2Relab_rerootItems`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## Keys of a tree -/

mutual
theorem RTree.keys_perm : ∀ t : RTree, t.keys.Perm (t.crossData.map Prod.fst ++ t.readoutsKND.map Prod.fst)
  | .equality cs => by simpa [RTree.keys, RTree.crossData, RTree.readoutsKND] using RForest.keys_perm cs
  | .crossing key p inv c => by
      simpa [RTree.keys, RTree.crossData, RTree.readoutsKND] using RTree.keys_perm c
  | .readout key _ _ _ => by simp [RTree.keys, RTree.crossData, RTree.readoutsKND]
  | .corner _ => by simp [RTree.keys, RTree.crossData, RTree.readoutsKND]

theorem RForest.keys_perm : ∀ cs : RForest, cs.keys.Perm (cs.crossData.map Prod.fst ++ cs.readoutsKND.map Prod.fst)
  | .nil => by simp [RForest.keys, RForest.crossData, RForest.readoutsKND]
  | .cons t rest => by
      simp only [RForest.keys, RForest.crossData, RForest.readoutsKND, List.map_append]
      refine ((RTree.keys_perm t).append (RForest.keys_perm rest)).trans ?_
      classical
      exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
end

mutual
theorem RTree.pathKeys_cross (k : ℕ) : ∀ t : RTree, ∀ κ ∈ t.pathKeys k, κ ∈ t.crossData.map Prod.fst
  | .equality cs, κ, h => RForest.pathKeys_cross k cs κ h
  | .crossing key _ _ c, κ, h => by
      simp only [RTree.pathKeys, List.mem_cons] at h
      rcases h with rfl | h
      · simp [RTree.crossData]
      · simp only [RTree.crossData, List.map_cons, List.mem_cons]
        exact Or.inr (RTree.pathKeys_cross k c κ h)
  | .readout _ _ _ _, κ, h => by simp [RTree.pathKeys] at h
  | .corner _, κ, h => by simp [RTree.pathKeys] at h

theorem RForest.pathKeys_cross (k : ℕ) : ∀ cs : RForest, ∀ κ ∈ cs.pathKeys k, κ ∈ cs.crossData.map Prod.fst
  | .nil, κ, h => by simp [RForest.pathKeys] at h
  | .cons t rest, κ, h => by
      simp only [RForest.pathKeys] at h
      simp only [RForest.crossData, List.map_append, List.mem_append]
      split_ifs at h
      · exact Or.inl (RTree.pathKeys_cross k t κ h)
      · exact Or.inr (RForest.pathKeys_cross k rest κ h)
end

/-! ## The re-rooted tree at a dart -/

namespace Record

variable (r : Record)

/-- The path of the re-rooting at the dart `j`: the keys of the crossings on the path from the root to the corner
leaf of `j`, none when `j` is the root. -/
def rootPath (j : ℕ) : List ℕ :=
  if (r.treeAt j).1 = j then [] else (r.treeAt j).2.pathKeys (r.graph.cornerNames.getD j 0)

variable {r}

theorem rerootAt_crossData (B j : ℕ)
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames)
    (hn : (r.treeAt j).2.keys.Nodup) :
    (r.rerootAt B j).crossData.Perm ((r.treeAt j).2.crossData.map (crossFlip B (r.rootPath j))) := by
  unfold Record.rerootAt Record.rootPath
  split
  · rw [map_crossFlip_of_not (by simp)]
  · have := RTree.crossData_rerootIn_perm B _ _ (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) (hk ‹_›) hn
    simpa [RTree.crossData] using this

theorem rerootAt_readoutsKND (B j : ℕ)
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames) :
    (r.rerootAt B j).readoutsKND.Perm (r.treeAt j).2.readoutsKND := by
  unfold Record.rerootAt
  split
  · exact List.Perm.refl _
  · have := RTree.readoutsKND_rerootIn_perm B _ _ (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) (hk ‹_›)
    simpa [RTree.readoutsKND] using this

theorem rootPath_cross (j : ℕ) : ∀ κ ∈ r.rootPath j, κ ∈ (r.treeAt j).2.crossData.map Prod.fst := by
  intro κ h
  unfold Record.rootPath at h
  split at h
  · simp at h
  · exact RTree.pathKeys_cross _ _ κ h

/-- **A key `B + κ` of the re-rooted tree** comes from a crossing `κ` on the path, the old keys lying below `B`. -/
theorem add_mem_rerootAt_keys (B j : ℕ)
    (hk : (r.treeAt j).1 ≠ j → r.graph.cornerNames.getD j 0 ∈ (r.treeAt j).2.cornerNames)
    (hn : (r.treeAt j).2.keys.Nodup) (hB : ∀ κ ∈ (r.treeAt j).2.keys, κ < B) (κ : ℕ) :
    B + κ ∈ (r.rerootAt B j).keys ↔ κ ∈ r.rootPath j := by
  rw [(RTree.keys_perm _).mem_iff, List.mem_append, ((rerootAt_crossData B j hk hn).map Prod.fst).mem_iff,
    ((rerootAt_readoutsKND B j hk).map Prod.fst).mem_iff]
  have hcB : ∀ c ∈ (r.treeAt j).2.crossData, c.1 < B := fun c hc => hB _ (RTree.key_mem_of_crossData _ c hc)
  have hrB : ∀ c ∈ (r.treeAt j).2.readoutsKND, c.1 < B := fun c hc => hB _ (RTree.key_mem_of_readouts _ c hc)
  constructor
  · rintro (h | h)
    · simp only [List.map_map, List.mem_map, Function.comp] at h
      obtain ⟨c, hc, e⟩ := h
      unfold crossFlip at e
      split at e
      · next hp => simp only at e; rw [← show c.1 = κ by omega]; exact hp
      · have := hcB c hc; omega
    · simp only [List.mem_map] at h
      obtain ⟨c, hc, e⟩ := h
      have := hrB c hc; omega
  · intro h
    left
    obtain ⟨c, hc, e⟩ := List.mem_map.mp (rootPath_cross j κ h)
    simp only [List.map_map, List.mem_map, Function.comp]
    exact ⟨c, hc, by simp [crossFlip, e, h]⟩

end Record

/-! ## The record -/

/-- **The contraction's re-rooting on the items**: the trees of `x` and `x'` re-rooted, every item relabelled. -/
def Record.m2Relab (r : Record) (d : ℕ) : Record :=
  { r with
    vertexTrees := r.vertexTrees.map fun v =>
      if v.1 = (r.treeAt (r.m2Ra d)).1 then (v.1, r.m2Tx d)
      else if v.1 = (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1 then (v.1, r.m2Tx' d) else v
    faces := r.faces.map fun f =>
      (f.1, f.2.1.map (List.map (relabel r.keyBound ((r.m2Tx d).keys ++ (r.m2Tx' d).keys))), f.2.2) }

section Relab

variable {r : Record} {d : ℕ}

/-- The keys of the crossings on the two re-rooting paths. -/
def Record.m2Path (r : Record) (d : ℕ) : List ℕ :=
  r.rootPath (r.m2Ra d) ++ r.rootPath (r.graph.R (r.graph.L (r.m2z d)))

/-- The new keys of the two re-rooted trees. -/
def Record.m2NewKeys (r : Record) (d : ℕ) : List ℕ := (r.m2Tx d).keys ++ (r.m2Tx' d).keys

/-- **The facts of the graph and the trees used by the re-rooting**: the vertex trees have distinct root darts, the
trees of `x` and `x'` are two of them, the corner leaves of `ra` and `R (L z)` lie in their trees, and the keys of the
trees are distinct. -/
structure M2RelabFacts (r : Record) (d : ℕ) : Prop where
  roots : (r.vertexTrees.map Prod.fst).Nodup
  hx : r.treeAt (r.m2Ra d) ∈ r.vertexTrees
  hx' : r.treeAt (r.graph.R (r.graph.L (r.m2z d))) ∈ r.vertexTrees
  hne : (r.treeAt (r.m2Ra d)).1 ≠ (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1
  hk : (r.treeAt (r.m2Ra d)).1 ≠ r.m2Ra d →
    r.graph.cornerNames.getD (r.m2Ra d) 0 ∈ (r.treeAt (r.m2Ra d)).2.cornerNames
  hk' : (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1 ≠ r.graph.R (r.graph.L (r.m2z d)) →
    r.graph.cornerNames.getD (r.graph.R (r.graph.L (r.m2z d))) 0 ∈
      (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).2.cornerNames
  keys : (r.rtrees.flatMap RTree.keys).Nodup

theorem eq_of_fst_eq {l : List (ℕ × RTree)} (h : (l.map Prod.fst).Nodup) {v w : ℕ × RTree} (hv : v ∈ l) (hw : w ∈ l)
    (e : v.1 = w.1) : v = w := by
  induction l with
  | nil => exact absurd hv List.not_mem_nil
  | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at h
      have key : ∀ x ∈ l, x.1 ≠ a.1 := fun x hx e' => h.1 (e' ▸ List.mem_map_of_mem hx)
      rcases List.mem_cons.mp hv with hv | hv <;> rcases List.mem_cons.mp hw with hw | hw
      · rw [hv, hw]
      · exact absurd (by rw [← e, hv]) (key w hw)
      · exact absurd (by rw [e, hw]) (key v hv)
      · exact ih h.2 hv hw

theorem flatMap_nodup_mem {α : Type} {f : α → List ℕ} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ v ∈ l, (f v).Nodup
  | [], _, v, hv => absurd hv List.not_mem_nil
  | a :: l, h, v, hv => by
      rw [List.flatMap_cons] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (List.nodup_append.mp h).1
      · exact flatMap_nodup_mem (List.nodup_append.mp h).2.1 v hv

theorem flatMap_disj {α : Type} {f : α → List ℕ} : ∀ {l : List α}, (l.flatMap f).Nodup → ∀ v ∈ l, ∀ w ∈ l, v ≠ w →
    ∀ κ ∈ f v, κ ∉ f w
  | [], _, v, hv, _, _, _, _, _, _ => absurd hv List.not_mem_nil
  | a :: l, h, v, hv, w, hw, hvw, κ, hκv, hκw => by
      rw [List.flatMap_cons] at h
      have hd := (List.nodup_append.mp h).2.2
      rcases List.mem_cons.mp hv with h1 | h1 <;> rcases List.mem_cons.mp hw with h2 | h2
      · exact hvw (h1.trans h2.symm)
      · rw [h1] at hκv; exact hd κ hκv κ (List.mem_flatMap.mpr ⟨w, h2, hκw⟩) rfl
      · rw [h2] at hκw; exact hd κ hκw κ (List.mem_flatMap.mpr ⟨v, h1, hκv⟩) rfl
      · exact flatMap_disj (List.nodup_append.mp h).2.1 v h1 w h2 hvw κ hκv hκw

theorem keyBound_gt (r : Record) {t : RTree} (ht : t ∈ r.rtrees) {κ : ℕ} (hκ : κ ∈ t.keys) : κ < r.keyBound := by
  have : κ ∈ r.usedKeys := List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hκ⟩)
  have h₁ : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x h; exact absurd h List.not_mem_nil
    | cons y l ih =>
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have := h₁ this
  unfold Record.keyBound
  omega

variable (F : M2RelabFacts r d)
include F

theorem M2RelabFacts.vkeys : (r.vertexTrees.flatMap fun v => v.2.keys).Nodup := by
  have := F.keys
  unfold Record.rtrees at this
  rw [List.flatMap_append, List.flatMap_map] at this
  exact (List.nodup_append.mp this).1

theorem M2RelabFacts.disj {v w : ℕ × RTree} (hv : v ∈ r.vertexTrees) (hw : w ∈ r.vertexTrees) (hvw : v ≠ w) :
    ∀ κ ∈ v.2.keys, κ ∉ w.2.keys := by
  exact flatMap_disj F.vkeys v hv w hw hvw

theorem M2RelabFacts.treeKeys {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : v.2.keys.Nodup :=
  flatMap_nodup_mem F.vkeys v hv

omit F in
theorem M2RelabFacts.lt_B {t : RTree} (ht : t ∈ r.rtrees) : ∀ κ ∈ t.keys, κ < r.keyBound :=
  fun κ hκ => keyBound_gt r ht hκ

omit F in
theorem M2RelabFacts.vtree_mem {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) : v.2 ∈ r.rtrees :=
  List.mem_append_left _ (List.mem_map_of_mem hv)

/-- **The new keys are the old keys of the paths, moved by `B`.** -/
theorem M2RelabFacts.add_mem_newKeys (κ : ℕ) :
    r.keyBound + κ ∈ r.m2NewKeys d ↔ κ ∈ r.m2Path d := by
  unfold Record.m2NewKeys Record.m2Path Record.m2Tx Record.m2Tx'
  rw [List.mem_append, List.mem_append,
    Record.add_mem_rerootAt_keys _ _ F.hk (F.treeKeys F.hx) (M2RelabFacts.lt_B (M2RelabFacts.vtree_mem F.hx)),
    Record.add_mem_rerootAt_keys _ _ F.hk' (F.treeKeys F.hx') (M2RelabFacts.lt_B (M2RelabFacts.vtree_mem F.hx'))]

omit F in
theorem crossFlip_eq (B : ℕ) (S N : List ℕ) (hSN : ∀ κ, B + κ ∈ N ↔ κ ∈ S) (c : ℕ × ℕ × Bool) :
    crossFlip B S c = (rerootKey B N c.1, c.2.1, if B + c.1 ∈ N then !c.2.2 else c.2.2) := by
  unfold crossFlip rerootKey
  by_cases h : c.1 ∈ S
  · rw [if_pos h, if_pos ((hSN c.1).mpr h), if_pos ((hSN c.1).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((hSN c.1).mp h')), if_neg (fun h' => h ((hSN c.1).mp h'))]

omit F in
theorem rootPath_sub_keys (r : Record) (j : ℕ) : ∀ κ ∈ r.rootPath j, κ ∈ (r.treeAt j).2.keys := by
  intro κ h
  have := Record.rootPath_cross j κ h
  exact (RTree.keys_perm _).mem_iff.mpr (List.mem_append_left _ this)

/-- **The crossings of each vertex tree after the re-rooting.** -/
theorem M2RelabFacts.vcross {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) :
    (if v.1 = (r.treeAt (r.m2Ra d)).1 then (v.1, r.m2Tx d)
      else if v.1 = (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1 then (v.1, r.m2Tx' d) else v).2.crossData.Perm
      (v.2.crossData.map (crossFlip r.keyBound (r.m2Path d))) := by
  set vx := r.treeAt (r.m2Ra d)
  set vx' := r.treeAt (r.graph.R (r.graph.L (r.m2z d)))
  have hxx' : vx ≠ vx' := fun e => F.hne (congrArg Prod.fst e)
  split_ifs with h1 h2
  · have hv' : v = vx := eq_of_fst_eq F.roots hv F.hx h1
    subst hv'
    refine (Record.rerootAt_crossData _ _ F.hk (F.treeKeys F.hx)).trans ?_
    unfold Record.m2Path
    refine (List.map_congr_left fun c hc => ?_).symm ▸ List.Perm.refl _
    have hc' := RTree.key_mem_of_crossData _ c hc
    have hn : c.1 ∉ r.rootPath (r.graph.R (r.graph.L (r.m2z d))) :=
      fun h => F.disj F.hx F.hx' hxx' c.1 hc' (rootPath_sub_keys r _ c.1 h)
    simp [crossFlip, hn]
  · have hv' : v = vx' := eq_of_fst_eq F.roots hv F.hx' h2
    subst hv'
    refine (Record.rerootAt_crossData _ _ F.hk' (F.treeKeys F.hx')).trans ?_
    unfold Record.m2Path
    refine (List.map_congr_left fun c hc => ?_).symm ▸ List.Perm.refl _
    have hc' := RTree.key_mem_of_crossData _ c hc
    have hn : c.1 ∉ r.rootPath (r.m2Ra d) :=
      fun h => F.disj F.hx' F.hx hxx'.symm c.1 hc' (rootPath_sub_keys r _ c.1 h)
    simp [crossFlip, hn]
  · rw [map_crossFlip_of_not]
    intro c hc h
    have hc' := RTree.key_mem_of_crossData _ c hc
    unfold Record.m2Path at h
    rcases List.mem_append.mp h with h | h
    · exact F.disj hv F.hx (fun e => h1 (by rw [e])) c.1 hc' (rootPath_sub_keys r _ c.1 h)
    · exact F.disj hv F.hx' (fun e => h2 (by rw [e])) c.1 hc' (rootPath_sub_keys r _ c.1 h)

theorem M2RelabFacts.vread {v : ℕ × RTree} (hv : v ∈ r.vertexTrees) :
    (if v.1 = (r.treeAt (r.m2Ra d)).1 then (v.1, r.m2Tx d)
      else if v.1 = (r.treeAt (r.graph.R (r.graph.L (r.m2z d)))).1 then (v.1, r.m2Tx' d) else v).2.readoutsKND.Perm
      v.2.readoutsKND := by
  split_ifs with h1 h2
  · rw [eq_of_fst_eq F.roots hv F.hx h1]; exact Record.rerootAt_readoutsKND _ _ F.hk
  · rw [eq_of_fst_eq F.roots hv F.hx' h2]; exact Record.rerootAt_readoutsKND _ _ F.hk'
  · exact List.Perm.refl _

omit F in
theorem flatMap_perm_of_forall {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, (f a).Perm (g a)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => List.Perm.refl _
  | a :: l, h => by
      simp only [List.flatMap_cons]
      exact (h a (List.mem_cons_self ..)).append (flatMap_perm_of_forall fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem M2RelabFacts.stretch_off {t : RTree} (ht : t ∈ r.stretches.flatMap fun s => s.2.map Prod.snd) :
    ∀ c ∈ t.crossData, c.1 ∉ r.m2Path d := by
  intro c hc h
  have hk := F.keys
  unfold Record.rtrees at hk
  rw [List.flatMap_append] at hk
  have hd := (List.nodup_append.mp hk).2.2
  have hc' : c.1 ∈ (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys :=
    List.mem_flatMap.mpr ⟨t, ht, RTree.key_mem_of_crossData t c hc⟩
  unfold Record.m2Path at h
  rcases List.mem_append.mp h with h | h
  · exact hd c.1 (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem F.hx, rootPath_sub_keys r _ c.1 h⟩) c.1 hc' rfl
  · exact hd c.1 (List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem F.hx', rootPath_sub_keys r _ c.1 h⟩) c.1 hc' rfl

/-- **The crossings of the trees after the re-rooting**: those before, flipped on the two paths. -/
theorem M2RelabFacts.trees_cross :
    ((r.m2Relab d).trees.flatMap RTree.crossData).Perm
      ((r.trees.flatMap RTree.crossData).map (crossFlip r.keyBound (r.m2Path d))) := by
  unfold Record.trees
  simp only [Record.m2Relab, List.flatMap_append, List.map_append, List.map_map, List.flatMap_map, List.map_flatMap]
  refine List.Perm.append (flatMap_perm_of_forall fun v hv => F.vcross hv) ?_
  rw [List.flatMap_congr fun t ht => (map_crossFlip_of_not (F.stretch_off ht)).symm]

/-- **The readout leaves of the trees after the re-rooting** are those before. -/
theorem M2RelabFacts.trees_read :
    ((r.m2Relab d).trees.flatMap RTree.readoutsKND).Perm (r.trees.flatMap RTree.readoutsKND) := by
  unfold Record.trees
  simp only [Record.m2Relab, List.flatMap_append, List.flatMap_map]
  exact List.Perm.append (flatMap_perm_of_forall fun v hv => F.vread hv) (List.Perm.refl _)

end Relab

theorem lookup_none_of {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ}, (∀ v, (k, v) ∉ l) → l.lookup k = none
  | [], _, _ => rfl
  | (j, c) :: l, k, h => by
      have hkj : k ≠ j := fun e => h c (by rw [e]; exact List.mem_cons_self ..)
      have : (k == j) = false := by simpa using hkj
      rw [List.lookup_cons, this]
      exact lookup_none_of fun v hv => h v (List.mem_cons_of_mem _ hv)

theorem lookup_some_of {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, (l.map Prod.fst).Nodup →
    (k, b) ∈ l → l.lookup k = some b
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (j, c) :: l, k, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h with e | h
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp
    · have hkj : k ≠ j := fun e => hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) h)
      have : (k == j) = false := by simpa using hkj
      rw [List.lookup_cons, this]
      exact lookup_some_of hnd.2 h

theorem flatMap_crossingsKN (ts : List RTree) :
    ts.flatMap RTree.crossingsKN = (ts.flatMap RTree.crossData).map fun c => (c.1, c.2.1) := by
  rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossingsKN_eq t

theorem flatMap_crossingsKI (ts : List RTree) :
    ts.flatMap RTree.crossingsKI = (ts.flatMap RTree.crossData).map fun c => (c.1, c.2.2) := by
  rw [List.map_flatMap]; exact List.flatMap_congr fun t _ => RTree.crossingsKI_eq t

theorem keyBound_gt_item (r : Record) {it : RItem} (hit : it ∈ r.allItems) : it.key < r.keyBound := by
  have : it.key ∈ r.usedKeys := List.mem_append_right _ (List.mem_map_of_mem hit)
  have h₁ : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro x h; exact absurd h List.not_mem_nil
    | cons y l ih =>
      intro x h
      rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  have := h₁ this
  unfold Record.keyBound
  omega

theorem flatMap_keys_perm : ∀ ts : List RTree, (ts.flatMap RTree.keys).Perm
    ((ts.flatMap RTree.crossData).map Prod.fst ++ (ts.flatMap RTree.readoutsKND).map Prod.fst)
  | [] => by simp
  | t :: ts => by
      simp only [List.flatMap_cons, List.map_append]
      refine ((RTree.keys_perm t).append (flatMap_keys_perm ts)).trans ?_
      classical
      exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega

section RelabItems

variable {r : Record} {d : ℕ} (F : M2RelabFacts r d)
include F

theorem M2RelabFacts.crossFlip_m2 (c : ℕ × ℕ × Bool) :
    crossFlip r.keyBound (r.m2Path d) c = (rerootKey r.keyBound (r.m2NewKeys d) c.1, c.2.1,
      if r.keyBound + c.1 ∈ r.m2NewKeys d then !c.2.2 else c.2.2) :=
  crossFlip_eq _ _ _ F.add_mem_newKeys c

theorem M2RelabFacts.allKeys :
    ((r.trees.flatMap RTree.crossData).map Prod.fst ++ (r.trees.flatMap RTree.readoutsKND).map Prod.fst).Nodup :=
  (flatMap_keys_perm r.trees).nodup_iff.mp F.keys

theorem M2RelabFacts.crossKeys : ∀ c ∈ r.trees.flatMap RTree.crossData, c.1 < r.keyBound := by
  intro c hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact keyBound_gt r ht (RTree.key_mem_of_crossData t c hc)

theorem M2RelabFacts.readKeys : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, c.1 < r.keyBound := by
  intro c hc
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
  exact keyBound_gt r ht (RTree.key_mem_of_readouts t c hc)

theorem M2RelabFacts.read_off : ∀ c ∈ r.trees.flatMap RTree.readoutsKND, r.keyBound + c.1 ∉ r.m2NewKeys d := by
  intro c hc h
  rw [F.add_mem_newKeys] at h
  have hd := (List.nodup_append.mp F.allKeys).2.2
  have hcr : c.1 ∈ (r.trees.flatMap RTree.crossData).map Prod.fst := by
    unfold Record.m2Path at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨c', hc', e⟩ := List.mem_map.mp (Record.rootPath_cross _ c.1 h)
      exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem F.hx), hc'⟩, e⟩
    · obtain ⟨c', hc', e⟩ := List.mem_map.mp (Record.rootPath_cross _ c.1 h)
      exact List.mem_map.mpr ⟨c', List.mem_flatMap.mpr ⟨_, List.mem_append_left _ (List.mem_map_of_mem F.hx'), hc'⟩, e⟩
  exact hd _ hcr _ (List.mem_map_of_mem hc) rfl

/-- **The re-rooting of the contraction is a renaming of the letters of the items.** -/
theorem m2Relab_rerootItems :
    Record.RerootItems r.keyBound (r.m2NewKeys d) r (r.m2Relab d) where
  program := rfl
  exprs := rfl
  forms := rfl
  faces := rfl
  itemKeys := fun it hit => keyBound_gt_item r hit
  crossKeys := by
    intro x hx
    unfold Record.crossingItems at hx
    rw [flatMap_crossingsKN] at hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact F.crossKeys c hc
  readKeys := by
    intro x hx
    exact F.readKeys x hx
  crossings := by
    intro x
    unfold Record.crossingItems
    rw [flatMap_crossingsKN, flatMap_crossingsKN, (F.trees_cross.map _).mem_iff]
    simp only [List.map_map, List.mem_map, Function.comp, F.crossFlip_m2]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨(c.1, c.2.1), ⟨c, hc, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨c, hc, rfl⟩
  readouts := by
    intro x
    unfold Record.readoutItems
    rw [F.trees_read.mem_iff]
    constructor
    · intro hx; refine ⟨x, hx, ?_⟩; unfold rerootKey; rw [if_neg (F.read_off x hx)]
    · rintro ⟨y, hy, rfl⟩; unfold rerootKey; rw [if_neg (F.read_off y hy)]; exact hy
  invs := by
    intro κ hκ
    unfold Record.crossingInvs
    rw [flatMap_crossingsKI, flatMap_crossingsKI]
    have hnd : ((r.trees.flatMap RTree.crossData).map Prod.fst).Nodup := (List.nodup_append.mp F.allKeys).1
    have hLn : (r.trees.flatMap RTree.crossData).Nodup := hnd.of_map Prod.fst
    have hinj : ∀ a ∈ r.trees.flatMap RTree.crossData, ∀ b ∈ r.trees.flatMap RTree.crossData, a.1 = b.1 → a = b := fun a ha b hb e => List.inj_on_of_nodup_map hnd ha hb e
    have hnd₁ : ((((r.m2Relab d).trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)).map Prod.fst).Nodup := by
      rw [List.map_map, (F.trees_cross.map _).nodup_iff, List.map_map]
      refine List.Nodup.map_on (fun a ha b hb e => hinj a ha b hb ?_) hLn
      simp only [Function.comp, F.crossFlip_m2] at e
      exact rerootKey_inj (F.crossKeys a ha) (F.crossKeys b hb) e
    have hmem₁ : ∀ x, x ∈ ((r.m2Relab d).trees.flatMap RTree.crossData).map (fun c => (c.1, c.2.2)) ↔
        ∃ c ∈ r.trees.flatMap RTree.crossData, x = (rerootKey r.keyBound (r.m2NewKeys d) c.1,
          if r.keyBound + c.1 ∈ r.m2NewKeys d then !c.2.2 else c.2.2) := by
      intro x
      rw [(F.trees_cross.map _).mem_iff]
      simp only [List.map_map, List.mem_map, Function.comp, F.crossFlip_m2]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
    by_cases hex : ∃ c ∈ r.trees.flatMap RTree.crossData, c.1 = κ
    · obtain ⟨c, hc, rfl⟩ := hex
      have e0 := lookup_some_of (l := (r.trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)) (k := c.1)
        (b := c.2.2) (by rw [List.map_map]; exact hnd) (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rw [e0, Option.map_some]
      exact lookup_some_of hnd₁ ((hmem₁ _).mpr ⟨c, hc, rfl⟩)
    · rw [lookup_none_of (l := (r.trees.flatMap RTree.crossData).map fun c => (c.1, c.2.2)) (fun v hv => by
          obtain ⟨c, hc, e⟩ := List.mem_map.mp hv
          exact hex ⟨c, hc, congrArg Prod.fst e⟩), Option.map_none]
      refine lookup_none_of fun w hw => ?_
      obtain ⟨c, hc, e⟩ := (hmem₁ _).mp hw
      exact hex ⟨c, hc, rerootKey_inj (F.crossKeys c hc) hκ (congrArg Prod.fst e).symm⟩

end RelabItems

end SymPlGH.Paper.Section14Record
