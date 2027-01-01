module

public import SymPlGH.Paper.Section14RecordMoveShadedInvEntries
public import SymPlGH.Paper.Section14RecordNormStepsItems

/-!
# The shaded bigon on records: the items of the readings after the move (Lemma 14.9(a), proof of Lemma 14.23)

The items of the readings after the shaded bigon are the items of the readings before it and the items of the two
grafts, re-keyed (`Record.sbRR`), through the steps of the two normal forms, some sides of removed crossings
dropped (`Record.sb_items_src`). An item of a tree that the move keeps is left alone. An item of the old tree of `x`,
re-keyed, or of the graft at `P_x` is an item of the new tree at `x` before its normal form, and goes to items of `nx`;
likewise at `y` (`Record.sb_items_nx`, `Record.sb_items_ny`). So every item of a reading after the move is an item of
a tree (`Record.sb_itemsOfTrees`, `Record.sbF_itemsOfTrees`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-! ## The items of the grafts -/

theorem RForest.ritems_ofListS_eq : ∀ ts : List RTree, (RForest.ofListS ts).ritems = ts.flatMap RTree.ritems
  | [] => rfl
  | t :: ts => by simp [RForest.ofListS, RForest.ritems, RForest.ritems_ofListS_eq ts]

/-- The items of the trees of the left side are items of the graft at `P_x`. -/
theorem xgR_ritems_left (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) :
    ∀ f ∈ fs, f.1 = false → ∀ it ∈ f.2.ritems, it ∈ (xgR key p fs).ritems := by
  intro f hf h1 it hit
  have hm : it ∈ (RTree.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))).ritems := by
    simp only [RTree.ritems, RForest.ritems_ofListS_eq, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨f.2, ⟨f, ⟨hf, by simp [h1]⟩, rfl⟩, hit⟩
  cases p with
  | some p =>
    simp only [xgR, RTree.ritems, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl hm)
  | none => exact hm

/-- The items of the trees of the right side are items of the graft at `Q_y`. -/
theorem ygR_ritems_right : ∀ (fs : List (Bool × RTree)) (ks : List ℕ) (ns : List (Option ℕ)),
    ∀ f ∈ fs, f.1 = true → ∀ it ∈ f.2.ritems, it ∈ (ygR fs ks ns).ritems
  | [], _, _, f, hf, _, _, _ => by cases hf
  | g :: fs, ks, ns, f, hf, h1, it, hit => by
    unfold ygR
    rcases List.mem_cons.mp hf with rfl | hf
    · simp only [h1, ↓reduceIte, RTree.ritems, RForest.ritems, List.append_nil, List.mem_append]
      exact Or.inl hit
    · have ih : ∀ ks ns, it ∈ (ygR fs ks ns).ritems := fun ks ns => ygR_ritems_right fs ks ns f hf h1 it hit
      split
      · simp only [RTree.ritems, RForest.ritems, List.append_nil, List.mem_append]
        exact Or.inr (ih _ _)
      · split
        · simp only [RTree.ritems, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl (ih _ _))
        · exact ih _ _

theorem RItem.reroot_key_cases (b : ℕ) (keys : List ℕ) (it : RItem) :
    (it.reroot b keys).key = it.key ∨ (it.reroot b keys).key = b + it.key := by
  unfold RItem.reroot
  split
  · split <;> simp
  · simp

theorem headD_mem_sub {α : Type} {l : List (List α)} {x : α} (h : x ∈ l.headD []) : ∃ e ∈ l, x ∈ e := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, List.mem_cons_self, h⟩

theorem getLastD_mem_sub {α : Type} {l : List (List α)} {x : α} (h : x ∈ l.getLastD []) : ∃ e ∈ l, x ∈ e := by
  rw [List.getLastD_eq_getLast?] at h
  cases hl : l.getLast? with
  | none => rw [hl] at h; simp at h
  | some e => rw [hl] at h; exact ⟨e, List.mem_of_getLast? hl, h⟩

namespace Record

variable {r : Record} {d : ℕ}

section Shape

variable (hI : RunInv K r) (h : SBShape r d)
include hI h

/-- **Keys away from the two ends and the removed stretches are left alone** by the steps of the normal forms and by
the re-rooting. -/
theorem sb_key_untouched {κ : ℕ} (hκ : κ < r.sbKeyBound) (nX : κ ∉ (r.sbX d).keys) (nY : κ ∉ (r.sbY d).keys)
    (nL : κ ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I))
    (nR : κ ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) :
    (∀ x ∈ (r.sbParts d).steps, κ ∉ x.touched) ∧ κ ∉ (r.sbParts d).vx.2 ∧ κ ∉ (r.sbParts d).vy.2 := by
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  refine ⟨fun x hx hm => ?_, fun hm => nX (sbRerootAt_keys_sub _ _ _ _ _ hm),
    fun hm => nY (sbRerootAt_keys_sub _ _ _ _ _ hm)⟩
  rcases sb_steps_touched hI h x hx _ hm with h' | h' | h'
  · rcases hXm _ h' with h'' | h'' | h'' | h''
    · exact nX h''
    · omega
    · omega
    · exact nL h''
  · rcases hYm _ h' with h'' | h'' | h'' | h''
    · exact nY h''
    · omega
    · omega
    · exact nR h''
  · omega

/-- **The keys of the new trees at `x` and `y` before their normal forms are apart.** -/
theorem sb_XY_disj {κ : ℕ}
    (hx : κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys)
    (hy : κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys) :
    False := by
  obtain ⟨hnd, hlt⟩ := sb_old_parts hI h
  obtain ⟨-, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨-, hYm⟩ := sb_pre_y_keys hI h
  set b := r.sbKeyBound
  have c1 := List.nodup_iff_count_le_one.mp hnd κ
  have c2 := List.nodup_iff_count_le_one.mp hnd (κ - b)
  have l1 : 0 < (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ →
      κ < b := fun hc => hlt κ (List.count_pos_iff.mp hc)
  have l2 : 0 < (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count
        (κ - b) → κ - b < b := fun hc => hlt _ (List.count_pos_iff.mp hc)
  simp only [List.count_append] at c1 c2 l1 l2
  rcases hXm κ hx with a | a | a | a <;> rcases hYm κ hy with c | c | c | c
  all_goals first
    | omega
    | (have := List.count_pos_iff.mpr a; have := List.count_pos_iff.mpr c; omega)
    | (have := List.count_pos_iff.mpr a; omega)
    | (have := List.count_pos_iff.mpr c; omega)
    | (have := List.count_pos_iff.mpr a.2; have := List.count_pos_iff.mpr c.2; omega)
    | (have := List.count_pos_iff.mpr a.2; omega)
    | (have := List.count_pos_iff.mpr c.2; omega)

omit hI h in
theorem applyAll_append (a b : List NormStep) (l : List RItem) :
    NormStep.applyAll (a ++ b) l = NormStep.applyAll b (NormStep.applyAll a l) := by
  simp [NormStep.applyAll, List.foldl_append]

omit hI h in
theorem applyAll_untouched (steps : List NormStep) (l : List RItem)
    (hu : ∀ x ∈ steps, ∀ it ∈ l, it.key ∉ x.touched) : NormStep.applyAll steps l = l := by
  rw [NormStep.applyAll_eq_fuseSteps]; exact fuseSteps_of_untouched steps l hu

/-- **An item of the new tree at `x` before its normal form goes to items of `nx`.** -/
theorem sb_items_nx : ∀ it ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
    (r.sbParts d).vx.1.2).ritems, ∀ it' ∈ NormStep.applyAll (r.sbParts d).steps [it],
      it' ∈ (r.sbParts d).nx.1.ritems := by
  intro it hit it' hit'
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  have hx := Record.sb_pre_x hI d
  have hy := Record.sb_pre_y hI d
  have hnx : (r.sbParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := rfl
  have hny : (r.sbParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 := rfl
  have nI := RTree.norm_ritems _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1 hx.2.2 hXn
  rw [← hnx] at nI
  obtain ⟨-, kA, -⟩ := RTree.norm_keys _ ((r.sbParts d).sLL.2, F₀) hXn hx.2.1
  rw [← hnx] at kA
  have tY := RTree.norm_touched _ (r.sbParts d).nx.2.1 hYn hy.2.1
  rw [← hny] at tY
  have hsteps : (r.sbParts d).steps = (r.sbParts d).nx.2.2 ++ (r.sbParts d).ny.2.2 := rfl
  rw [hsteps, applyAll_append, applyAll_untouched (r.sbParts d).ny.2.2] at hit'
  · exact nI it hit it' hit'
  · intro x hx' it₂ hit₂ hm
    have hk := RTree.key_mem_keys_of_ritems _ it₂ (nI it hit it₂ hit₂)
    rcases tY x hx' _ hm with h₁ | h₁ <;> rcases kA _ hk with h₂ | h₂
    · exact sb_XY_disj hI h h₂ h₁
    · rcases hYm _ h₁ with h₃ | h₃ | h₃ | h₃
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; tauto); omega
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h₃.2)))
        omega
      · omega
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; tauto); omega
    · have : F₀ ≤ (r.sbParts d).nx.2.1.2 := (RTree.norm_keys _ ((r.sbParts d).sLL.2, F₀) hXn hx.2.1).2.2
      have := hx.2.1 _ h₂; omega
    · omega

/-- **An item of the new tree at `y` before its normal form goes to items of `ny`.** -/
theorem sb_items_ny : ∀ it ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
    (r.sbParts d).vy.1.2).ritems, ∀ it' ∈ NormStep.applyAll (r.sbParts d).steps [it],
      it' ∈ (r.sbParts d).ny.1.ritems := by
  intro it hit it' hit'
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  obtain ⟨hXn, hXm⟩ := sb_pre_x_keys hI h
  obtain ⟨hYn, hYm⟩ := sb_pre_y_keys hI h
  have hx := Record.sb_pre_x hI d
  have hy := Record.sb_pre_y hI d
  have hnx : (r.sbParts d).nx = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).norm ((r.sbParts d).sLL.2, F₀) := rfl
  have hny : (r.sbParts d).ny = (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).norm (r.sbParts d).nx.2.1 := rfl
  have nI := RTree.norm_ritems _ (r.sbParts d).nx.2.1 (Record.sb_norm_x hI d shadedKit₀ false).backward hy.1 hy.2.1
    hy.2.2 hYn
  rw [← hny] at nI
  have tX := RTree.norm_touched _ ((r.sbParts d).sLL.2, F₀) hXn hx.2.1
  rw [← hnx] at tX
  have hsteps : (r.sbParts d).steps = (r.sbParts d).nx.2.2 ++ (r.sbParts d).ny.2.2 := rfl
  rw [hsteps, applyAll_append, applyAll_untouched (r.sbParts d).nx.2.2] at hit'
  · exact nI it hit it' hit'
  · intro x hx' it₂ hit₂ hm
    rw [List.mem_singleton] at hit₂
    subst hit₂
    have hk := RTree.key_mem_keys_of_ritems _ it₂ hit
    rcases tX x hx' _ hm with h₁ | h₁
    · exact sb_XY_disj hI h h₁ hk
    · rcases hYm _ hk with h₂ | h₂ | h₂ | h₂
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; tauto); omega
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h₂.2)))
        omega
      · omega
      · have := (sb_old_parts hI h).2 _ (by simp only [List.mem_append]; tauto); omega

/-- The old keys by parts: each key in at most one part. -/
theorem sb_seg_count (κ : ℕ) : (sbOtherVKeys r d).count κ + (sbOtherSKeys r d).count κ + (r.sbX d).keys.count κ +
    (r.sbY d).keys.count κ + (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ +
    (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ ≤ 1 := by
  have := List.nodup_iff_count_le_one.mp (sb_old_parts hI h).1 κ
  simpa only [List.count_append] using this

/-- The old keys by parts lie below the bound. -/
theorem sb_seg_lt {κ : ℕ} (hc : 0 < (sbOtherVKeys r d).count κ + (sbOtherSKeys r d).count κ +
    (r.sbX d).keys.count κ + (r.sbY d).keys.count κ + (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ +
    (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ) : κ < r.sbKeyBound := by
  refine (sb_old_parts hI h).2 κ (List.count_pos_iff.mp ?_)
  simpa only [List.count_append] using hc

omit hI h in
theorem sb_rerootAt_ritems (c : DartCode) (b : ℕ) (v : ℕ × RTree) (r' : ℕ)
    (hk : v.1 ≠ r' → c.sbCname r' ∈ v.2.cornerNames) (hnd : v.2.keys.Nodup) :
    ∀ it ∈ v.2.ritems, it.reroot b (sbRerootAt c b v r').2 ∈ (sbRerootAt c b v r').1.2.ritems := by
  intro it hit
  unfold sbRerootAt
  split
  · rw [RItem.reroot_eq_self b (List.not_mem_nil)]; exact hit
  · next hne => exact (RTree.ritems_rerootIn_mem b _ v.2 _ (hk hne) hnd).1 it hit

omit h in
theorem sb_tree_keys_nodup {t : RTree} (ht : t ∈ r.trees) : t.keys.Nodup :=
  hI.keysNodup.sublist (sublist_flatMap_mem_sb (f := RTree.keys) ht)

omit hI in
theorem sbX_mem : r.sbX d ∈ r.trees :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, getD_mem_face _ _ _ h.ix_lt, rfl⟩)

omit hI in
theorem sbY_mem : r.sbY d ∈ r.trees :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, getD_mem_face _ _ _ h.iy_lt, rfl⟩)

omit hI in
/-- The two normal forms are trees after the move. -/
theorem sb_nx_ny_mem : (r.sbParts d).nx.1 ∈ (r.sb d).trees ∧ (r.sbParts d).ny.1 ∈ (r.sb d).trees := by
  set V' := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1)).set (r.sbParts d).iy
    ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1) with hV'
  have hl : V'.length = r.vertexTrees.length := by simp [hV']
  have hgx : V'.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, (r.sbParts d).nx.1) := by
    rw [hV', list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt),
      List.getElem_set_self]
  have hgy : V'.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, (r.sbParts d).ny.1) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]
  have mem : ∀ k, k < V'.length → (V'.getD k (0, .equality .nil)).2 ∈ (r.sb d).trees := by
    intro k hk
    refine List.mem_append_left _ ?_
    rw [Record.sb_vertexTrees]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, getD_mem_face _ _ _ hk, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · have := mem _ (hl ▸ h.ix_lt); rwa [hgx] at this
  · have := mem _ (hl ▸ h.iy_lt); rwa [hgy] at this

/-- **An item of the graft at `P_x` goes to items of `nx`.** -/
theorem sb_xg_items : ∀ it ∈ (r.sbParts d).xg.ritems, ∀ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it],
    it' ∈ (r.sbParts d).nx.1.ritems := by
  intro it hit it' hit'
  have hk := RTree.key_mem_keys_of_ritems _ it hit
  have hk' := (xgR_keys_subperm (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).subset hk
  have nP : ∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, it.key ≠ κ := by
    intro κ hκ e
    subst e
    have hκ' : it.key ∈ (r.sbX d).keys ∨ it.key ∈ (r.sbY d).keys := by
      rcases List.mem_append.mp hκ with h' | h'
      · exact Or.inl (sbRerootAt_keys_sub _ _ _ _ _ h')
      · exact Or.inr (sbRerootAt_keys_sub _ _ _ _ _ h')
    have c := sb_seg_count hI h it.key
    rcases List.mem_cons.mp hk' with e | e
    · rcases hκ' with h' | h'
      · have := sb_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
      · have := sb_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
    · have := List.count_pos_iff.mpr e
      rcases hκ' with h' | h' <;> (have := List.count_pos_iff.mpr h'; omega)
  have hrr : r.sbRR d it = it := by
    unfold Record.sbRR
    rw [RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_right _ hm) rfl),
      RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_left _ hm) rfl)]
  rw [hrr] at hit'
  have hc : r.graph.sbCname (r.graph.sbP d) ∈ (r.sbParts d).vx.1.2.cornerNames :=
    List.count_pos_iff.mp (by rw [h.cornerP]; omega)
  exact sb_items_nx hI h it (RTree.ritems_sbSubstCorner_new _ _ _ hc it hit) it' hit'

/-- **An item of the graft at `Q_y` goes to items of `ny`.** -/
theorem sb_yg_items : ∀ it ∈ (r.sbParts d).yg.ritems, ∀ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it],
    it' ∈ (r.sbParts d).ny.1.ritems := by
  intro it hit it' hit'
  set b := r.sbKeyBound
  have hk := RTree.key_mem_keys_of_ritems _ it hit
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hk' := hyg.subset hk
  have nP : ∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, it.key ≠ κ := by
    intro κ hκ e
    subst e
    have hκ' : it.key ∈ (r.sbX d).keys ∨ it.key ∈ (r.sbY d).keys := by
      rcases List.mem_append.mp hκ with h' | h'
      · exact Or.inl (sbRerootAt_keys_sub _ _ _ _ _ h')
      · exact Or.inr (sbRerootAt_keys_sub _ _ _ _ _ h')
    have c := sb_seg_count hI h it.key
    rcases List.mem_append.mp hk' with e | e
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp e
      rcases hκ' with h' | h'
      · have := sb_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
      · have := sb_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
    · have := List.count_pos_iff.mpr e
      rcases hκ' with h' | h' <;> (have := List.count_pos_iff.mpr h'; omega)
  have hrr : r.sbRR d it = it := by
    unfold Record.sbRR
    rw [RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_right _ hm) rfl),
      RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_left _ hm) rfl)]
  rw [hrr] at hit'
  have hc : r.graph.sbCname (r.graph.sbQ d) ∈ (r.sbParts d).vy.1.2.cornerNames :=
    List.count_pos_iff.mp (by rw [h.cornerQ]; omega)
  exact sb_items_ny hI h it (RTree.ritems_sbSubstCorner_new _ _ _ hc it hit) it' hit'

/-- **An item of a reading before the move goes to items of the trees after it.** -/
theorem sb_old_items : ∀ it ∈ r.allItems, ∀ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it],
    it' ∈ (r.sb d).rtrees.flatMap RTree.ritems := by
  intro it hit it' hit'
  obtain ⟨hnx, hny⟩ := sb_nx_ny_mem h
  set b := r.sbKeyBound
  obtain ⟨t, ht, hitt⟩ := List.mem_flatMap.mp (hI.itemsOfTrees it hit)
  have hkt := RTree.key_mem_keys_of_ritems t it hitt
  have c := sb_seg_count hI h it.key
  -- an item of a tree that the move keeps
  have keep : t ∈ (r.sb d).trees → (it.key ∈ sbOtherVKeys r d ∨ it.key ∈ sbOtherSKeys r d) →
      it' ∈ (r.sb d).rtrees.flatMap RTree.ritems := by
    intro htk ho
    have hpos : 0 < (sbOtherVKeys r d).count it.key + (sbOtherSKeys r d).count it.key := by
      rcases ho with ho | ho <;> (have := List.count_pos_iff.mpr ho; omega)
    obtain ⟨hu, nx', ny'⟩ := sb_key_untouched hI h (sb_seg_lt hI h (κ := it.key) (by omega))
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
      (fun hm => by have := List.count_pos_iff.mpr hm; omega) (fun hm => by have := List.count_pos_iff.mpr hm; omega)
    have hrr : r.sbRR d it = it := by
      unfold Record.sbRR; rw [RItem.reroot_eq_self _ ny', RItem.reroot_eq_self _ nx']
    rw [hrr, applyAll_untouched _ _ (fun x hx it₂ hit₂ => by rw [List.mem_singleton.mp hit₂]; exact hu x hx)]
      at hit'
    rw [List.mem_singleton.mp hit']
    exact List.mem_flatMap.mpr ⟨t, htk, hitt⟩
  rcases List.mem_append.mp ht with hv | hs
  · obtain ⟨v, hvV, rfl⟩ := List.mem_map.mp hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvV
    have hgk : r.vertexTrees.getD k (0, .equality .nil) = r.vertexTrees[k] := List.getD_eq_getElem _ _ hk
    by_cases hx : k = (r.sbParts d).ix
    · -- the tree of `x`
      subst hx
      have hX : r.vertexTrees[(r.sbParts d).ix].2 = r.sbX d := by rw [Record.sbX, hgk]
      rw [hX] at hitt hkt
      have ny' : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
        have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
        have := List.count_pos_iff.mpr hm'
        have := List.count_pos_iff.mpr hkt
        omega
      have h1 := sb_rerootAt_ritems r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX (sb_tree_keys_nodup hI (sbX_mem h)) it hitt
      have hrr : r.sbRR d it = it.reroot b (r.sbParts d).vx.2 := by
        unfold Record.sbRR; rw [RItem.reroot_eq_self _ ny']
      rw [hrr] at hit'
      exact List.mem_flatMap.mpr ⟨_, hnx, sb_items_nx hI h _ (RTree.ritems_sbSubstCorner _ _ _ _ h1) it' hit'⟩
    by_cases hy : k = (r.sbParts d).iy
    · -- the tree of `y`
      subst hy
      have hY : r.vertexTrees[(r.sbParts d).iy].2 = r.sbY d := by rw [Record.sbY, hgk]
      rw [hY] at hitt hkt
      have h1 := sb_rerootAt_ritems r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
        (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY (sb_tree_keys_nodup hI (sbY_mem h)) it hitt
      have nx' : (it.reroot b (r.sbParts d).vy.2).key ∉ (r.sbParts d).vx.2 := fun hm => by
        have hm' : (it.reroot b (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
        have hYc := List.count_pos_iff.mpr hkt
        rcases RItem.reroot_key_cases b (r.sbParts d).vy.2 it with e | e
        · rw [e] at hm'
          have := List.count_pos_iff.mpr hm'
          omega
        · rw [e] at hm'
          have := r.keys_lt_sbKeyBound _ (sbX_mem h) _ hm'
          omega
      have hrr : r.sbRR d it = it.reroot b (r.sbParts d).vy.2 := by
        unfold Record.sbRR; rw [RItem.reroot_eq_self _ nx']
      rw [hrr] at hit'
      exact List.mem_flatMap.mpr ⟨_, hny, sb_items_ny hI h _ (RTree.ritems_sbSubstCorner _ _ _ _ h1) it' hit'⟩
    · -- another vertex tree
      refine keep ?_ (Or.inl ?_)
      · refine List.mem_append_left _ ?_
        rw [Record.sb_vertexTrees]
        refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, getD_mem_face _ k (0, .equality .nil) (by simpa using hk), rfl⟩, ?_⟩
        rw [list_getD_set_ne _ _ _ (Ne.symm hy), list_getD_set_ne _ _ _ (Ne.symm hx), hgk]
      · refine List.mem_flatMap.mpr ⟨r.vertexTrees.getD k (0, .equality .nil), List.mem_map.mpr ⟨k, ?_, rfl⟩, ?_⟩
        · simp [hk, hx, hy]
        · rw [hgk]; exact hkt
  · obtain ⟨s, hsS, hts⟩ := List.mem_flatMap.mp hs
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hts
    by_cases hks : ubKeep r.graph d s.1 = true
    · refine keep ?_ (Or.inr ?_)
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(rankBelow (ubKeep r.graph d) s.1, s.2), ?_,
          List.mem_map.mpr ⟨f, hf, rfl⟩⟩)
        rw [Record.sb_stretches]
        exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hsS, hks⟩, rfl⟩
      · exact List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hsS, hks⟩, List.mem_flatMap.mpr ⟨f, hf, hkt⟩⟩
    · have hfJI : f ∈ (r.sbParts d).J ++ (r.sbParts d).I := h.removed.subset
        (List.mem_flatMap.mpr ⟨s, List.mem_filter.mpr ⟨hsS, by simpa using hks⟩, hf⟩)
      cases hf1 : f.1
      · exact List.mem_flatMap.mpr ⟨_, hnx, sb_xg_items hI h it
          (xgR_ritems_left _ _ _ f hfJI hf1 it hitt) it' hit'⟩
      · exact List.mem_flatMap.mpr ⟨_, hny, sb_yg_items hI h it
          (ygR_ritems_right _ _ _ f hfJI hf1 it hitt) it' hit'⟩

omit hI h in
theorem entry_getD_items {i : ℕ} {e : List RItem} {x : RItem} (he : e ∈ (r.faces.getD i ([], [], 0)).2.1)
    (hx : x ∈ e) : x ∈ r.allItems := by
  by_cases hi : i < r.faces.length
  · exact List.mem_flatMap.mpr ⟨_, getD_mem_face _ _ _ hi, List.mem_flatten.mpr ⟨e, he, hx⟩⟩
  · rw [List.getD_eq_default _ _ (by omega)] at he; cases he

omit hI h in
/-- **The items after the shaded bigon come from the items before it and those of the grafts**, re-keyed and through
the steps of the normal forms. -/
theorem sb_items_src : ∀ it' ∈ (r.sb d).allItems, ∃ it, (it ∈ r.allItems ∨ it ∈ (r.sbParts d).xg.ritems ∨
    it ∈ (r.sbParts d).yg.ritems) ∧ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it] := by
  intro it' h'
  obtain ⟨f, hf, hfe⟩ := List.mem_flatMap.mp h'
  obtain ⟨e', he', hit'⟩ := List.mem_flatten.mp hfe
  have T : ∀ e : List RItem, it' ∈ NormStep.applyAll (r.sbParts d).steps (e.map (r.sbRR d)) →
      ∃ it ∈ e, it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it] := by
    intro e he
    rw [NormStep.applyAll_eq_flatMap] at he
    obtain ⟨y, hy, hy'⟩ := List.mem_flatMap.mp he
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
    exact ⟨it, hit, hy'⟩
  have G : ∀ {i : ℕ} {e : List RItem}, e ∈ (r.faces.getD i ([], [], 0)).2.1 →
      ∀ x ∈ e, x ∈ r.allItems := fun he x hx => entry_getD_items he hx
  have hM : ∀ e ∈ (r.sbMerged d).2.1, it' ∈ e → ∃ it, (it ∈ r.allItems ∨ it ∈ (r.sbParts d).xg.ritems ∨
      it ∈ (r.sbParts d).yg.ritems) ∧ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it] := by
    intro e he hit
    simp only [Record.sbMerged, renumberFace, Record.sbMerged₀, Record.sbMents, List.map_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hit₀ := (List.mem_filter.mp hit).1
    obtain ⟨it, hit, hit'⟩ := T e₀ hit₀
    refine ⟨it, ?_, hit'⟩
    have g₁ : ∀ e ∈ (r.sbG₁ d).2.1, e ∈ (r.sbF₁ d).2.1 := fun e he => List.mem_rotate.mp he
    have g₂ : ∀ e ∈ (r.sbG₂ d).2.1, e ∈ (r.sbF₂ d).2.1 := fun e he => List.mem_rotate.mp he
    have mid : ∀ {l : List (List RItem)} {e : List RItem}, e ∈ (l.drop 1).dropLast → e ∈ l :=
      fun h => List.mem_of_mem_drop ((List.dropLast_sublist _).subset h)
    rcases List.mem_append.mp he₀ with hb | hb <;> rcases List.mem_cons.mp hb with rfl | hb
    · simp only [Record.sbE₁', List.mem_append] at hit
      rcases hit with (h₁ | h₁) | h₁
      · obtain ⟨e, he, hx⟩ := headD_mem_sub h₁
        exact Or.inl (G (g₁ e he) it hx)
      · exact Or.inr (Or.inl h₁)
      · obtain ⟨e, he, hx⟩ := getLastD_mem_sub (List.mem_of_mem_drop h₁)
        exact Or.inl (G (g₂ e he) it hx)
    · exact Or.inl (G (g₁ e₀ (mid hb)) it hit)
    · simp only [Record.sbE₂', List.mem_append] at hit
      rcases hit with (h₁ | h₁) | h₁
      · obtain ⟨e, he, hx⟩ := headD_mem_sub h₁
        exact Or.inl (G (g₂ e he) it hx)
      · exact Or.inr (Or.inr h₁)
      · obtain ⟨e, he, hx⟩ := getLastD_mem_sub (List.mem_of_mem_drop h₁)
        exact Or.inl (G (g₁ e he) it hx)
    · exact Or.inl (G (g₂ e₀ (mid hb)) it hit)
  have hO : ∀ g ∈ r.sbOthers d, ∀ e ∈ g.2.1, it' ∈ e → ∃ it, (it ∈ r.allItems ∨ it ∈ (r.sbParts d).xg.ritems ∨
      it ∈ (r.sbParts d).yg.ritems) ∧ it' ∈ NormStep.applyAll (r.sbParts d).steps [r.sbRR d it] := by
    intro g hg e he hit
    simp only [Record.sbOthers, List.mem_map, List.mem_filter, List.mem_range] at hg
    obtain ⟨k, -, rfl⟩ := hg
    simp only [renumberFace, List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    obtain ⟨it, hit, hit'⟩ := T e₀ hit
    exact ⟨it, Or.inl (G he₀ it hit), hit'⟩
  rw [Record.sb_faces] at hf
  split at hf
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact hM e' he' hit'
    · exact hO f hf e' he' hit'
  · rcases List.mem_append.mp hf with hf | hf
    · exact hO f hf e' he' hit'
    · rw [List.mem_singleton.mp hf] at he'; exact hM e' he' hit'

/-- **Every item of a reading after the shaded bigon is an item of a tree.** -/
theorem sb_itemsOfTrees : ∀ it ∈ (r.sb d).allItems, it ∈ (r.sb d).rtrees.flatMap RTree.ritems := by
  intro it' h'
  obtain ⟨hnx, hny⟩ := sb_nx_ny_mem h
  obtain ⟨it, hsrc, hit'⟩ := sb_items_src it' h'
  rcases hsrc with h₁ | h₁ | h₁
  · exact sb_old_items hI h it h₁ it' hit'
  · exact List.mem_flatMap.mpr ⟨_, hnx, sb_xg_items hI h it h₁ it' hit'⟩
  · exact List.mem_flatMap.mpr ⟨_, hny, sb_yg_items hI h it h₁ it' hit'⟩

/-- **Every item of a reading after the shaded bigon with its forms is an item of a tree.** -/
theorem sbF_itemsOfTrees (ops : KitFormOps K Kt letters bank Gen) :
    ∀ it ∈ (r.sbF d ops).allItems, it ∈ (r.sbF d ops).rtrees.flatMap RTree.ritems := by
  obtain ⟨j, c, hfa⟩ : ∃ j c, (r.sbF d ops).faces = (r.sb d).faces.modify j (fun f => (f.1, f.2.1, c)) :=
    ⟨_, _, rfl⟩
  have e : (r.sbF d ops).allItems = (r.sb d).allItems := by
    unfold Record.allItems
    rw [hfa]
    have : ((r.sb d).faces.modify j (fun f => (f.1, f.2.1, c))).map (fun f => f.2.1.flatten) =
        (r.sb d).faces.map (fun f => f.2.1.flatten) := by
      apply List.ext_getElem (by simp)
      intro m h₁ h₂
      simp only [List.getElem_map, List.getElem_modify]
      split <;> rfl
    rw [List.flatMap_def, List.flatMap_def, this]
  rw [e]
  exact sb_itemsOfTrees hI h

end Shape

end Record

end SymPlGH.Paper.Section14Record
