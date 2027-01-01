module

public import SymPlGH.Paper.Section14RecordNodesShadedBigonNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedPreItems

/-!
# The near sides of the crossings before the normal forms of the shaded bigon are read (Lemma 14.39 (b))

Every crossing of the trees before the normal forms of the shaded bigon, but the removed ones, has its near side in an
entry of the readings after the merge (`Record.sbPostMerge_nearCov`), when every side of every crossing of the record
before the move is read in it: a crossing of a tree away from the bigon, or of a re-rooted vertex tree, is read where
its side (the far side on the path of the re-rooting) was read before the move, in a face away from the bigon or in
the merged face; a crossing of a graft is read in the graft, in the merged face.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

mutual
/-- The near side of a crossing of a tree is an item of the tree. -/
theorem RTree.near_mem_ritems : ∀ t : RTree, ∀ c ∈ t.crossT, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ t.ritems
  | .equality cs, c, hc => RForest.near_mem_ritems cs c hc
  | .crossing key p inv t, c, hc => by
    simp only [RTree.crossT, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [RTree.ritems]
    · simp only [RTree.ritems, List.mem_cons, List.mem_append]
      exact .inr (.inl (RTree.near_mem_ritems t c hc))
  | .readout _ _ _ _, c, hc => by simp [RTree.crossT] at hc
  | .corner _, c, hc => by simp [RTree.crossT] at hc
theorem RForest.near_mem_ritems : ∀ cs : RForest, ∀ c ∈ cs.crossT,
    (⟨c.1, some false, c.2.1⟩ : RItem) ∈ cs.ritems
  | .nil, c, hc => by simp [RForest.crossT] at hc
  | .cons t rest, c, hc => by
    simp only [RForest.crossT, List.mem_append] at hc
    simp only [RForest.ritems, List.mem_append]
    rcases hc with hc | hc
    · exact .inl (RTree.near_mem_ritems t c hc)
    · exact .inr (RForest.near_mem_ritems rest c hc)
end

theorem RItem.reroot_far {b : ℕ} {keys : List ℕ} {κ p : ℕ} (h : κ ∈ keys) :
    (⟨κ, some true, p⟩ : RItem).reroot b keys = ⟨b + κ, some false, p⟩ := by
  unfold RItem.reroot; simp [h]

/-- An entry of a face, by the place of an entry `j`: the entries before it, after it, or it. -/
theorem mem_flatten_split {E : List (List RItem)} {y : RItem} (hy : y ∈ E.flatten) (j : ℕ) :
    y ∈ (E.take j).reverse.flatten ∨ y ∈ (E.drop (j + 1)).reverse.flatten ∨ y ∈ E.getD j [] := by
  obtain ⟨l, hl, hyl⟩ := List.mem_flatten.mp hy
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  rcases Nat.lt_trichotomy k j with h | rfl | h
  · exact .inl (List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr (List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩), hyl⟩)
  · exact .inr (.inr (by rw [List.getD_eq_getElem _ _ hk]; exact hyl))
  · refine .inr (.inl (List.mem_flatten.mpr ⟨_, List.mem_reverse.mpr ?_, hyl⟩))
    rw [List.mem_drop_iff_getElem]
    exact ⟨k - (j + 1), by omega, by congr 1; omega⟩

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

section Keys

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- The keys of the trees of the stretches of the bigon lie on no path of the re-rooting. -/
theorem sb_stretch_key_off_path {κ : ℕ}
    (hκ : κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨ κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) :
    κ ∉ (r.sbParts d).vx.2 ∧ κ ∉ (r.sbParts d).vy.2 := by
  obtain ⟨hnd, -⟩ := sb_old_parts hI h
  refine ⟨fun hS => ?_, fun hS => ?_⟩
  · rcases hκ with hκ | hκ
    · exact count_two_false hnd (sb_vx_path_keys h κ hS) hκ (by simp only [List.count_append]; omega)
    · exact count_two_false hnd (sb_vx_path_keys h κ hS) hκ (by simp only [List.count_append]; omega)
  · rcases hκ with hκ | hκ
    · exact count_two_false hnd (sb_vy_path_keys h κ hS) hκ (by simp only [List.count_append]; omega)
    · exact count_two_false hnd (sb_vy_path_keys h κ hS) hκ (by simp only [List.count_append]; omega)

omit hI h in
theorem sb_xg_keys' : ∀ κ ∈ (r.sbParts d).xg.keys,
    κ = 2 * r.sbKeyBound ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  have hxg := xgR_keys_subperm (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  exact fun κ hκ => List.mem_cons.mp (List.Subperm.subset hxg hκ)

omit hI h in
theorem sb_yg_keys' : ∀ κ ∈ (r.sbParts d).yg.keys,
    2 * r.sbKeyBound + 1 ≤ κ ∨ κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  intro κ hκ
  rcases List.mem_append.mp (List.Subperm.subset hyg hκ) with h' | h'
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h'
    exact .inl (by omega)
  · exact .inr h'

/-- **An item of a graft is not re-rooted.** -/
theorem sbRR_graft {it : RItem} (hit : it ∈ (r.sbParts d).xg.ritems ∨ it ∈ (r.sbParts d).yg.ritems) :
    r.sbRR d it = it := by
  obtain ⟨hx, hy⟩ := sb_pathKeys_lt hI d
  have off : it.key ∉ (r.sbParts d).vx.2 ∧ it.key ∉ (r.sbParts d).vy.2 := by
    rcases hit with hit | hit
    · rcases sb_xg_keys' _ (RTree.ritems_keys _ it hit) with he | he
      · exact ⟨fun hm => by have := hx _ hm; omega, fun hm => by have := hy _ hm; omega⟩
      · exact sb_stretch_key_off_path hI h (.inl he)
    · rcases sb_yg_keys' _ (RTree.ritems_keys _ it hit) with he | he
      · exact ⟨fun hm => by have := hx _ hm; omega, fun hm => by have := hy _ hm; omega⟩
      · exact sb_stretch_key_off_path hI h (.inr he)
  unfold Record.sbRR
  rw [RItem.reroot_of_not_mem off.2, RItem.reroot_of_not_mem off.1]

end Keys

section Faces

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

theorem sbPostFace_mem : r.sbPostFace d ops ∈ r.sbPostMergeFaces d ops := by
  unfold Record.sbPostMergeFaces
  split <;> simp

/-- **An item of the merged reading, of a crossing that is not removed, stands in an entry after the merge.** -/
theorem sbPost_entry_of_merged (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d) {it : RItem}
    (hit : it ∈ r.sbReading₀ d) (hk : it.key ∉ r.sbStubKeysM d) :
    ∃ f ∈ r.sbPostMergeFaces d ops, ∃ e ∈ f.2.1, it ∈ e := by
  refine ⟨_, sbPostFace_mem ops, _, List.mem_singleton_self _, ?_⟩
  rw [stubsFilter_eq, Record.sbMergedRot_eq hI d h hFS]
  exact List.mem_filter.mpr ⟨hit, by simpa [Record.sbStubKeysM] using hk⟩

/-- **An item of a face before the move**, not of the stretches of the bigon, re-rooted, stands in an entry after the
merge, when its crossing is not removed. -/
theorem sbPost_entry_of_old (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {e : List RItem} (he : e ∈ f.2.1) {y : RItem}
    (hy : y ∈ e) (hI' : y ∉ stretchItemsOf (r.sbParts d).I) (hJ' : y ∉ stretchItemsOf (r.sbParts d).J)
    (hk : (r.sbRR d y).key ∉ r.sbStubKeysM d) :
    ∃ f ∈ r.sbPostMergeFaces d ops, ∃ e ∈ f.2.1, r.sbRR d y ∈ e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hyE : y ∈ r.faces[i].2.1.flatten := List.mem_flatten.mpr ⟨e, he, hy⟩
  by_cases h₁ : i = r.sbI₁ d
  · subst h₁
    have e₁ : r.faces[r.sbI₁ d] = r.sbF₁ d := by
      show _ = r.faces.getD _ _; rw [List.getD_eq_getElem]
    rw [e₁] at hyE
    refine sbPost_entry_of_merged ops hI h hFS ?_ hk
    rw [sbReading₀_split hI d hFS]
    have hp := Record.sb_entry_starts hI (sbF₁_mem hFS) hFS.q_mem
    have e' : r.graph.right.getD (r.graph.sbQ d) 0 = r.graph.sbE₁ d := hR.1
    rw [e'] at hp
    have hp' : stretchItemsOf (r.sbParts d).I <+:
        (r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) [] := hp
    obtain ⟨rest, hrest⟩ := hp'
    have hy' : y ∈ r.sbY₁ d ++ r.sbRotO₁ d := by
      unfold Record.sbY₁ Record.sbRotO₁
      rcases mem_flatten_split hyE ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) with hy | hy | hy
      · exact List.mem_append_left _ (List.mem_append_right _ hy)
      · exact List.mem_append_right _ hy
      · rw [← hrest] at hy ⊢
        rcases List.mem_append.mp hy with hy | hy
        · exact absurd hy hI'
        · exact List.mem_append_left _ (List.mem_append_left _ (by simpa using hy))
    simp only [List.mem_append, List.mem_map]
    exact .inr (.inr (.inl ⟨y, List.mem_append.mp hy', rfl⟩))
  by_cases h₂ : i = r.sbI₂ d
  · subst h₂
    have e₂ : r.faces[r.sbI₂ d] = r.sbF₂ d := by
      show _ = r.faces.getD _ _; rw [List.getD_eq_getElem]
    rw [e₂] at hyE
    refine sbPost_entry_of_merged ops hI h hFS ?_ hk
    rw [sbReading₀_split hI d hFS]
    have hp := Record.sb_entry_starts hI (sbF₂_mem hFS) hFS.p_mem
    have e' : r.graph.right.getD (r.graph.sbP d) 0 = r.graph.sbE₂ d := hR.2
    rw [e'] at hp
    have hp' : stretchItemsOf (r.sbParts d).J <+:
        (r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) [] := hp
    obtain ⟨rest, hrest⟩ := hp'
    simp only [List.mem_append, List.mem_map]
    rcases mem_flatten_split hyE ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) with hy | hy | hy
    · exact .inl ⟨y, .inl hy, rfl⟩
    · exact .inl ⟨y, .inr hy, rfl⟩
    · rw [← hrest] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact absurd hy hJ'
      · refine .inr (.inr (.inr (.inr ⟨y, ?_, rfl⟩)))
        unfold Record.sbRest₂
        rw [← hrest]; simpa using hy
  · have hmem : i ∈ r.sbOtherIdx d := by
      unfold Record.sbOtherIdx
      simp [hi, h₁, h₂]
    have hpf : ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.sbRR d)),
        (r.faces.getD i ([], [], 0)).2.2) ∈ r.sbPostMergeFaces d ops := by
      have : _ ∈ r.sbPreFaces d := List.mem_map_of_mem (f := fun i =>
        ((r.faces.getD i ([], [], 0)).1, (r.faces.getD i ([], [], 0)).2.1.map (List.map (r.sbRR d)),
          (r.faces.getD i ([], [], 0)).2.2)) hmem
      unfold Record.sbPostMergeFaces
      split
      · exact List.mem_cons_of_mem _ this
      · exact List.mem_append_left _ this
    refine ⟨_, hpf, e.map (r.sbRR d), ?_, List.mem_map_of_mem hy⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.mem_map_of_mem he

end Faces

section Cover

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- The keys of the old parts other than the stretches of the bigon are no keys of those stretches. -/
theorem sb_old_not_stretch {κ : ℕ}
    (hκ : κ ∈ sbOtherVKeys r d ∨ κ ∈ sbOtherSKeys r d ∨ κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys) :
    κ ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧ κ ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, -⟩ := sb_old_parts hI h
  refine ⟨fun hL => ?_, fun hR => ?_⟩ <;>
  rcases hκ with hκ | hκ | hκ | hκ <;>
  first
  | exact count_two_false hnd hκ hL (by simp only [List.count_append]; omega)
  | exact count_two_false hnd hκ hR (by simp only [List.count_append]; omega)

/-- The keys of the other trees lie on no path; those of `x` not on the path of `y`, those of `y` not on that of
`x`. -/
theorem sb_old_off_path {κ : ℕ} :
    ((κ ∈ sbOtherVKeys r d ∨ κ ∈ sbOtherSKeys r d) → κ ∉ (r.sbParts d).vx.2 ∧ κ ∉ (r.sbParts d).vy.2) ∧
    (κ ∈ (r.sbX d).keys → κ ∉ (r.sbParts d).vy.2) ∧ (κ ∈ (r.sbY d).keys → κ ∉ (r.sbParts d).vx.2) := by
  obtain ⟨hnd, -⟩ := sb_old_parts hI h
  refine ⟨fun hκ => ⟨fun hS => ?_, fun hS => ?_⟩, fun hκ hS => ?_, fun hκ hS => ?_⟩
  · have hX := sb_vx_path_keys h κ hS
    rcases hκ with hκ | hκ
    · exact count_two_false hnd hκ hX (by simp only [List.count_append]; omega)
    · exact count_two_false hnd hκ hX (by simp only [List.count_append]; omega)
  · have hY := sb_vy_path_keys h κ hS
    rcases hκ with hκ | hκ
    · exact count_two_false hnd hκ hY (by simp only [List.count_append]; omega)
    · exact count_two_false hnd hκ hY (by simp only [List.count_append]; omega)
  · exact count_two_false hnd hκ (sb_vy_path_keys h κ hS) (by simp only [List.count_append]; omega)
  · exact count_two_false hnd (sb_vx_path_keys h κ hS) hκ (by simp only [List.count_append]; omega)

omit hI h in
/-- An item of the stretches of the bigon has a key of their trees. -/
theorem sb_stretch_item_key {y : RItem}
    (hy : y ∈ stretchItemsOf (r.sbParts d).I ∨ y ∈ stretchItemsOf (r.sbParts d).J) :
    y.key ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨ y.key ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  have hm : ∃ g ∈ (r.sbParts d).J ++ (r.sbParts d).I, y.key ∈ g.2.keys := by
    rcases hy with hy | hy
    · obtain ⟨g, hg, hyg⟩ := List.mem_flatMap.mp hy
      exact ⟨g, List.mem_append_right _ hg, RTree.ritems_keys _ y hyg⟩
    · obtain ⟨g, hg, hyg⟩ := List.mem_flatMap.mp hy
      exact ⟨g, List.mem_append_left _ hg, RTree.ritems_keys _ y hyg⟩
  obtain ⟨g, hg, hk⟩ := hm
  cases hg1 : g.1
  · exact .inl (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hg1]⟩, hk⟩)
  · exact .inr (List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hg1]⟩, hk⟩)

end Cover

section Near

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

set_option maxHeartbeats 1000000 in
/-- **The near side of every crossing before the normal forms, but the removed ones, stands in an entry after the
merge**, when every side of every crossing of the record before the move is read in it. -/
theorem sbPostMerge_nearCov (hI : RunInv K r) (h : SBShape r d) (hFS : SBFaceShape r d)
    (hR : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d ∧ r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d)
    (hcovr : ∀ t ∈ r.trees, ∀ c ∈ t.crossT, ∀ s : Bool,
      ∃ f ∈ r.faces, ∃ e ∈ f.2.1, (⟨c.1, some s, c.2.1⟩ : RItem) ∈ e) :
    NearCov ((treesState (r.sbPreTrees d) (r.sbS₀ d)).dropKeys (r.sbStubKeysM d)) (r.sbPostMergeFaces d ops) := by
  intro c hc
  simp only [NState.dropKeys, treesState, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨hc, hcS⟩ := hc
  obtain ⟨t, ht, hct⟩ := List.mem_flatMap.mp hc
  obtain ⟨hpx, hpy⟩ := sb_pathKeys_lt hI d
  -- an old item, re-rooted to the near side
  have old : ∀ {y : RItem}, (∃ f ∈ r.faces, ∃ e ∈ f.2.1, y ∈ e) →
      (y.key ∈ sbOtherVKeys r d ∨ y.key ∈ sbOtherSKeys r d ∨ y.key ∈ (r.sbX d).keys ∨ y.key ∈ (r.sbY d).keys) →
      r.sbRR d y = ⟨c.1, some false, c.2.1⟩ →
      ∃ f ∈ r.sbPostMergeFaces d ops, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e := by
    intro y ⟨f, hf, e, he, hy⟩ hk hT
    have hns := sb_old_not_stretch hI h hk
    have hst : y ∉ stretchItemsOf (r.sbParts d).I ∧ y ∉ stretchItemsOf (r.sbParts d).J := by
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases sb_stretch_item_key (.inl hm) with h' | h'
        · exact hns.1 h'
        · exact hns.2 h'
      · rcases sb_stretch_item_key (.inr hm) with h' | h'
        · exact hns.1 h'
        · exact hns.2 h'
    rw [← hT]
    exact sbPost_entry_of_old ops hI h hFS hR hf he hy hst.1 hst.2 (by rw [hT]; exact hcS)
  -- an item of a graft
  have graft : (⟨c.1, some false, c.2.1⟩ : RItem) ∈ (r.sbParts d).xg.ritems ∨
      (⟨c.1, some false, c.2.1⟩ : RItem) ∈ (r.sbParts d).yg.ritems →
      ∃ f ∈ r.sbPostMergeFaces d ops, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e := by
    intro hg
    have hRR := sbRR_graft hI h hg
    refine sbPost_entry_of_merged ops hI h hFS ?_ hcS
    rw [sbReading₀_split hI d hFS]
    simp only [List.mem_append, List.mem_map]
    rcases hg with hg | hg
    · exact .inr (.inr (.inr (.inl ⟨_, hg, hRR⟩)))
    · exact .inr (.inl ⟨_, hg, hRR⟩)
  -- a re-rooted vertex tree
  have rerooted : ∀ (ix : ℕ) (r' : ℕ) (X : RTree),
      X = (r.vertexTrees.getD ix (0, .equality .nil)).2 →
      ((r.vertexTrees.getD ix (0, .equality .nil)).1 ≠ r' → r.graph.sbCname r' ∈ X.cornerNames) →
      (∀ κ ∈ X.keys, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys) →
      (∀ κ ∈ (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD ix (0, .equality .nil)) r').2,
        κ ∈ (r.sbParts d).vx.2 ∨ κ ∈ (r.sbParts d).vy.2) →
      (∀ κ ∈ X.keys, κ ∉ (r.sbParts d).vx.2 ∧ κ ∉ (r.sbParts d).vy.2 ∨
        κ ∈ (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD ix (0, .equality .nil)) r').2) →
      (∀ κ ∈ (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD ix (0, .equality .nil)) r').2,
        r.sbRR d ⟨κ, some true, c.2.1⟩ = ⟨r.sbKeyBound + κ, some false, c.2.1⟩) →
      c ∈ (sbRerootAt r.graph r.sbKeyBound (r.vertexTrees.getD ix (0, .equality .nil)) r').1.2.crossT →
      ix < r.vertexTrees.length →
      ∃ f ∈ r.sbPostMergeFaces d ops, ∃ e ∈ f.2.1, (⟨c.1, some false, c.2.1⟩ : RItem) ∈ e := by
    intro ix r' X hX hk hXk hpath hoff hflip hcx hix
    have hXr : X ∈ r.trees := by
      rw [hX, List.getD_eq_getElem _ _ hix]
      exact List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hix))
    have hnX : X.keys.Nodup := flatMap_nodup_mem hI.keysNodup _ hXr
    have hp := sbRerootAt_crossData_perm r.graph r.sbKeyBound (r.vertexTrees.getD ix (0, .equality .nil)) r'
      (hX ▸ hk) (hX ▸ hnX)
    rw [RTree.crossData_eq_crossT] at hp
    obtain ⟨y, hy, hyc⟩ := List.mem_map.mp (hp.subset hcx)
    rw [RTree.crossData_eq_crossT, ← hX] at hy
    have hyk : y.1 ∈ X.keys := by
      rw [← RTree.crossData_eq_crossT] at hy; exact RTree.key_mem_of_crossData X y hy
    have hk' : y.1 ∈ sbOtherVKeys r d ∨ y.1 ∈ sbOtherSKeys r d ∨ y.1 ∈ (r.sbX d).keys ∨ y.1 ∈ (r.sbY d).keys := by
      rcases hXk _ hyk with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
    unfold crossFlip at hyc
    split at hyc
    · next hS =>
      subst hyc
      obtain ⟨f, hf, e, he, hm⟩ := hcovr X hXr y hy true
      exact old ⟨f, hf, e, he, hm⟩ hk' (hflip _ hS)
    · next hS =>
      subst hyc
      obtain ⟨f, hf, e, he, hm⟩ := hcovr X hXr y hy false
      rcases hoff _ hyk with hoff' | hoff'
      · refine old ⟨f, hf, e, he, hm⟩ hk' ?_
        unfold Record.sbRR
        rw [RItem.reroot_of_not_mem (it := (⟨y.1, some false, y.2.1⟩ : RItem)) hoff'.2,
          RItem.reroot_of_not_mem (it := (⟨y.1, some false, y.2.1⟩ : RItem)) hoff'.1]
      · exact absurd hoff' hS
  have hfarX : ∀ κ ∈ (r.sbParts d).vx.2, r.sbRR d ⟨κ, some true, c.2.1⟩ = ⟨r.sbKeyBound + κ, some false, c.2.1⟩ := by
    intro κ hκ
    have hX := sb_vx_path_keys h κ hκ
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (it := (⟨κ, some true, c.2.1⟩ : RItem)) ((sb_old_off_path hI h).2.1 hX),
      RItem.reroot_far hκ]
  have hfarY : ∀ κ ∈ (r.sbParts d).vy.2, r.sbRR d ⟨κ, some true, c.2.1⟩ = ⟨r.sbKeyBound + κ, some false, c.2.1⟩ := by
    intro κ hκ
    unfold Record.sbRR
    rw [RItem.reroot_far hκ, RItem.reroot_of_not_mem (it := (⟨r.sbKeyBound + κ, some false, c.2.1⟩ : RItem))
      (fun hm => by have := hpx _ hm; simp at this)]
  unfold Record.sbPreTrees Record.sbTreesWith at ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
    obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
    have hkl : k < r.vertexTrees.length := by simpa using hk
    simp only [List.getElem_set] at hvk
    split_ifs at hvk with h₁ h₂
    · -- the tree of `y`
      subst hvk
      have hc' := (RTree.mem_crossT_substCorner _ _ _ c).mp hct
      rcases hc' with hc' | ⟨-, hc'⟩
      · rw [Record.sbParts_vy] at hc'
        refine rerooted (r.sbParts d).iy _ (r.sbY d) rfl h.rootY (fun κ hκ => .inr hκ)
          (fun κ hκ => .inr (by rw [Record.sbParts_vy]; exact hκ)) (fun κ hκ => ?_)
          (fun κ hκ => hfarY κ (by rw [Record.sbParts_vy]; exact hκ)) hc' h.iy_lt
        by_cases hm : κ ∈ (r.sbParts d).vy.2
        · exact .inr (by rw [← Record.sbParts_vy]; exact hm)
        · exact .inl ⟨(sb_old_off_path hI h).2.2 hκ, hm⟩
      · exact graft (.inr (RTree.near_mem_ritems _ c hc'))
    · -- the tree of `x`
      subst hvk
      have hc' := (RTree.mem_crossT_substCorner _ _ _ c).mp hct
      rcases hc' with hc' | ⟨-, hc'⟩
      · rw [Record.sbParts_vx] at hc'
        refine rerooted (r.sbParts d).ix _ (r.sbX d) rfl h.rootX (fun κ hκ => .inl hκ)
          (fun κ hκ => .inl (by rw [Record.sbParts_vx]; exact hκ)) (fun κ hκ => ?_)
          (fun κ hκ => hfarX κ (by rw [Record.sbParts_vx]; exact hκ)) hc' h.ix_lt
        by_cases hm : κ ∈ (r.sbParts d).vx.2
        · exact .inr (by rw [← Record.sbParts_vx]; exact hm)
        · exact .inl ⟨hm, (sb_old_off_path hI h).2.1 hκ⟩
      · exact graft (.inl (RTree.near_mem_ritems _ c hc'))
    · -- another vertex tree
      subst hvk
      have hvr : (r.vertexTrees[k]).2 ∈ r.trees :=
        List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hkl))
      have hkey : c.1 ∈ sbOtherVKeys r d := by
        unfold Record.sbOtherVKeys
        refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
        · simp [List.mem_filter, hkl, Ne.symm h₁, Ne.symm h₂]
        · rw [List.getD_eq_getElem _ _ hkl]
          rw [← RTree.crossData_eq_crossT] at hct
          exact RTree.key_mem_of_crossData _ c hct
      obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hvr c hct false
      have hoff := (sb_old_off_path hI h).1 (.inl hkey)
      refine old ⟨f, hf, e, he, hm⟩ (.inl hkey) ?_
      unfold Record.sbRR
      rw [RItem.reroot_of_not_mem (it := (⟨c.1, some false, c.2.1⟩ : RItem)) hoff.2,
        RItem.reroot_of_not_mem (it := (⟨c.1, some false, c.2.1⟩ : RItem)) hoff.1]
  · -- a hanging tree away from the bigon
    obtain ⟨s', hs', ht'⟩ := List.mem_flatMap.mp ht
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ht'
    have hgr : g.2 ∈ r.trees :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨s', (List.mem_filter.mp hs').1, List.mem_map_of_mem hg⟩)
    have hkey : c.1 ∈ sbOtherSKeys r d := by
      unfold Record.sbOtherSKeys
      refine List.mem_flatMap.mpr ⟨s', hs', List.mem_flatMap.mpr ⟨g, hg, ?_⟩⟩
      have hct' := hct
      rw [← RTree.crossData_eq_crossT] at hct'
      exact RTree.key_mem_of_crossData _ c hct'
    obtain ⟨f, hf, e, he, hm⟩ := hcovr _ hgr c hct false
    have hoff := (sb_old_off_path hI h).1 (.inr hkey)
    refine old ⟨f, hf, e, he, hm⟩ (.inr (.inl hkey)) ?_
    unfold Record.sbRR
    rw [RItem.reroot_of_not_mem (it := (⟨c.1, some false, c.2.1⟩ : RItem)) hoff.2,
      RItem.reroot_of_not_mem (it := (⟨c.1, some false, c.2.1⟩ : RItem)) hoff.1]

end Near

end Record

end SymPlGH.Paper.Section14Record
