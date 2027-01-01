module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvItemsPre

/-!
# The shaded doubled leaf on records: the items of the readings after the move (Lemma 14.9(b), proof of Lemma 14.23)

Away from the final digon, an item of a reading after the shaded doubled leaf comes from an item before the steps
(`Record.slS`), re-keyed (`Record.slRR`) and through the steps of the two normal forms. An item of a tree that the
move keeps is left alone. An item of the old tree of the hub, re-keyed, or of the graft of the hub is an item of the
new tree of the hub before its normal form, and goes to items of its normal form (`Record.sl_hub_items`). No item
before the steps is an item of the tree of the leaf or of a hanging tree of the leaf's side: those items are read
in the entries of `R d` and `L d` that the move removes (`sl_leaf_items_entry`), and the items are keyed. So every
item of a reading after the move is an item of a tree (`shadedLeafOp_itemsOfTrees`). The items before the steps are
distinct by key and side, they stay so re-keyed and through the steps, which write fresh keys, so the items after the
move are keyed (`shadedLeafOp_itemsKeyed`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace Record

variable {r : Record} {d : ℕ}

/-- The tree of the hub before its normal form. -/
def slHubPre (r : Record) (d : ℕ) : RTree := if r.graph.slSide d then r.slTx d else r.slTy d

section Shape

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

/-- The old keys by parts: each key in at most one part. -/
theorem sl_seg_count (κ : ℕ) : (sbOtherVKeys r d).count κ + (sbOtherSKeys r d).count κ + (r.sbX d).keys.count κ +
    (r.sbY d).keys.count κ + (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ +
    (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ ≤ 1 := by
  have := List.nodup_iff_count_le_one.mp (sl_old_parts hI h).1 κ
  simpa only [List.count_append] using this

/-- The old keys by parts lie below the bound. -/
theorem sl_seg_lt {κ : ℕ} (hc : 0 < (sbOtherVKeys r d).count κ + (sbOtherSKeys r d).count κ +
    (r.sbX d).keys.count κ + (r.sbY d).keys.count κ + (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ +
    (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ) : κ < r.sbKeyBound := by
  refine (sl_old_parts hI h).2 κ (List.count_pos_iff.mp ?_)
  simpa only [List.count_append] using hc

omit hI in
theorem slX_mem : r.sbX d ∈ r.trees :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, getD_mem_face _ _ _ h.ix_lt, rfl⟩)

omit hI in
theorem slY_mem : r.sbY d ∈ r.trees :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_, getD_mem_face _ _ _ h.iy_lt, rfl⟩)

/-- **The keys of the two trees before their normal forms are apart.** -/
theorem sl_XY_disj {κ : ℕ} (hx : κ ∈ (r.slTx d).keys) (hy : κ ∈ (r.slTy d).keys) : False := by
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI h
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
  have hx' : 0 < (r.sbX d).keys.count κ ∨ (b ≤ κ ∧ 0 < (r.sbX d).keys.count (κ - b)) ∨ κ = 2 * b ∨
      0 < (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ := by
    rcases sl_tx_keys_mem h hx with a | a | a | a
    exacts [Or.inl (List.count_pos_iff.mpr a), Or.inr (Or.inl ⟨a.1, List.count_pos_iff.mpr a.2⟩),
      Or.inr (Or.inr (Or.inl a)), Or.inr (Or.inr (Or.inr (List.count_pos_iff.mpr a)))]
  have hy' : 0 < (r.sbY d).keys.count κ ∨ (b ≤ κ ∧ 0 < (r.sbY d).keys.count (κ - b)) ∨
      (2 * b + 1 ≤ κ ∧ κ < 2 * b + 1 + (r.sbParts d).sL.1.length) ∨
      0 < (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ := by
    rcases sl_ty_keys_mem h hy with a | a | a | a
    exacts [Or.inl (List.count_pos_iff.mpr a), Or.inr (Or.inl ⟨a.1, List.count_pos_iff.mpr a.2⟩),
      Or.inr (Or.inr (Or.inl a)), Or.inr (Or.inr (Or.inr (List.count_pos_iff.mpr a)))]
  omega

/-- The keys of the tree of `y` before its normal form lie below the fresh key of the normal forms. -/
theorem sl_ty_lt {κ : ℕ} (hy : κ ∈ (r.slTy d).keys) : κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length := by
  have := sl_seg_count hI h κ
  rcases sl_ty_keys_mem h hy with c | c | c | c
  · have := sl_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr c; omega); omega
  · have := sl_seg_lt hI h (κ := κ - r.sbKeyBound) (by
      have := List.count_pos_iff.mpr c.2; have := sl_seg_count hI h (κ - r.sbKeyBound); omega); omega
  · omega
  · have := sl_seg_lt hI h (κ := κ) (by have := List.count_pos_iff.mpr c; omega); omega

/-- **An item of the tree of the hub before its normal form goes to items of its normal form.** -/
theorem sl_hub_items (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfin : r.graph.slFinal d = false) :
    ∀ it ∈ (r.slHubPre d).ritems, ∀ it' ∈ NormStep.applyAll (r.slParts d).steps [it],
      it' ∈ (r.slHubTree d).ritems := by
  intro it hit it' hit'
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hx := Record.sl_pre_x hI d
  have hy := Record.sl_pre_y hI d
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hkey : F₀ ≤ (r.slParts d).nx.2.1.2 := hok.keys
  have hsteps : (r.slParts d).steps = (r.slParts d).nx.2.2 ++ (r.slParts d).ny.2.2 := rfl
  rw [hsteps, applyAll_append] at hit'
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    have hpre : r.slHubPre d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
    have hhub : r.slHubTree d = (r.slParts d).ny.1 := by unfold Record.slHubTree; rw [hs]; rfl
    rw [hpre] at hit
    rw [hhub]
    have hYn : (r.slTy d).keys.Nodup := by rw [hty]; exact (sl_pre_y_keys hI h (hcnt.2 hcy)).1
    have tX := RTree.norm_touched' (r.slTx d) ((r.sbParts d).sLL.2, F₀)
    rw [← Record.slParts_nx] at tX
    rw [applyAll_untouched (r.slParts d).nx.2.2] at hit'
    · have nI := RTree.norm_ritems _ (r.slParts d).nx.2.1 hok.backward hy.1 hy.2.1 hy.2.2 hYn
      rw [← Record.slParts_ny] at nI
      exact nI it hit it' hit'
    · intro x hx' it₂ hit₂ hm
      rw [List.mem_singleton] at hit₂
      subst hit₂
      have hk := RTree.key_mem_keys_of_ritems _ it₂ hit
      rcases tX x hx' _ hm with h₁ | h₁
      · exact sl_XY_disj hI h h₁ hk
      · have := sl_ty_lt hI h hk; omega
  · -- the hub is `x`
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hpre : r.slHubPre d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
    have hhub : r.slHubTree d = (r.slParts d).nx.1 := by unfold Record.slHubTree; rw [hs]; rfl
    rw [hpre] at hit
    rw [hhub]
    have hXn : (r.slTx d).keys.Nodup := by rw [htx]; exact (sl_pre_x_keys hI h (hcnt.1 hcx)).1
    have nI := RTree.norm_ritems _ ((r.sbParts d).sLL.2, F₀) (Record.sb_sLL_spec hI d).2.1 hx.1 hx.2.1 hx.2.2 hXn
    rw [← Record.slParts_nx] at nI
    have kA := (RTree.norm_keys_sub (r.slTx d) ((r.sbParts d).sLL.2, F₀)).1
    rw [← Record.slParts_nx] at kA
    have tY := RTree.norm_touched' (r.slTy d) (r.slParts d).nx.2.1
    rw [← Record.slParts_ny] at tY
    rw [applyAll_untouched (r.slParts d).ny.2.2] at hit'
    · exact nI it hit it' hit'
    · intro x hx' it₂ hit₂ hm
      have hk := RTree.key_mem_keys_of_ritems _ it₂ (nI it hit it₂ hit₂)
      rcases tY x hx' _ hm with h₁ | h₁ <;> rcases kA _ hk with h₂ | h₂
      · exact sl_XY_disj hI h h₂ h₁
      · have := sl_ty_lt hI h h₁; omega
      · have := hx.2.1 _ h₂; omega
      · omega

/-- **An item of the old tree of the hub, re-keyed, is an item of the tree of the hub before its normal form.** -/
theorem sl_hub_old_items (hfin : r.graph.slFinal d = false) :
    ∀ it ∈ (if r.graph.slSide d then r.sbX d else r.sbY d).ritems, r.slRR d it ∈ (r.slHubPre d).ritems := by
  intro it hit
  set b := r.sbKeyBound
  have hkt := RTree.key_mem_keys_of_ritems _ it hit
  cases hs : r.graph.slSide d
  · -- the hub is `y`
    simp only [hs, Bool.false_eq_true, ↓reduceIte] at hit hkt
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hpre : r.slHubPre d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    rw [hpre, hty]
    have h1 := sb_rerootAt_ritems r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY (sb_tree_keys_nodup hI (slY_mem h)) it hit
    have c := sl_seg_count hI h it.key
    have nx' : (it.reroot b (r.sbParts d).vy.2).key ∉ (r.sbParts d).vx.2 := fun hm => by
      have hm' : (it.reroot b (r.sbParts d).vy.2).key ∈ (r.sbX d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
      have hYc := List.count_pos_iff.mpr hkt
      rcases RItem.reroot_key_cases b (r.sbParts d).vy.2 it with e | e
      · rw [e] at hm'
        have := List.count_pos_iff.mpr hm'
        omega
      · rw [e] at hm'
        have := r.keys_lt_sbKeyBound _ (slX_mem h) _ hm'
        omega
    have hrr : r.slRR d it = it.reroot b (r.sbParts d).vy.2 := by
      show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
      exact RItem.reroot_eq_self _ nx'
    rw [hrr]
    exact RTree.ritems_sbSubstCorner _ _ _ _ h1
  · -- the hub is `x`
    simp only [hs, ↓reduceIte] at hit hkt
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have hpre : r.slHubPre d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    rw [hpre, htx]
    have h1 := sb_rerootAt_ritems r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
      (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX (sb_tree_keys_nodup hI (slX_mem h)) it hit
    have c := sl_seg_count hI h it.key
    have ny' : it.key ∉ (r.sbParts d).vy.2 := fun hm => by
      have hm' : it.key ∈ (r.sbY d).keys := sbRerootAt_keys_sub _ _ _ _ _ hm
      have := List.count_pos_iff.mpr hm'
      have := List.count_pos_iff.mpr hkt
      omega
    have hrr : r.slRR d it = it.reroot b (r.sbParts d).vx.2 := by
      show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = _
      rw [RItem.reroot_eq_self _ ny']
    rw [hrr]
    exact RTree.ritems_sbSubstCorner _ _ _ _ h1

/-- **An item of the graft of the hub is left alone by the re-keying and is an item of the tree of the hub before its
normal form.** -/
theorem sl_gh_items (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (hfin : r.graph.slFinal d = false) :
    ∀ it ∈ (r.slGh d).ritems, r.slRR d it = it ∧ it ∈ (r.slHubPre d).ritems := by
  intro it hit
  set b := r.sbKeyBound
  have hk := RTree.key_mem_keys_of_ritems _ it hit
  have hpath : ∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys := by
    intro κ hκ
    rcases List.mem_append.mp hκ with h' | h'
    · exact Or.inl (sbRerootAt_keys_sub _ _ _ _ _ h')
    · exact Or.inr (sbRerootAt_keys_sub _ _ _ _ _ h')
  have c := sl_seg_count hI h it.key
  have rr_of : (∀ κ ∈ (r.sbParts d).vx.2 ++ (r.sbParts d).vy.2, it.key ≠ κ) → r.slRR d it = it := by
    intro nP
    show RItem.reroot b (r.sbParts d).vx.2 (RItem.reroot b (r.sbParts d).vy.2 it) = it
    rw [RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_right _ hm) rfl),
      RItem.reroot_eq_self _ (fun hm => nP _ (List.mem_append_left _ hm) rfl)]
  cases hs : r.graph.slSide d
  · -- the graft at `Q_y`
    have hgh : r.slGh d = (r.sbParts d).yg := by unfold Record.slGh; rw [hs]; rfl
    rw [hgh] at hit hk
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
    have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
    have hk' := hyg.subset hk
    refine ⟨rr_of fun κ hκ e => ?_, ?_⟩
    · subst e
      rcases List.mem_append.mp hk' with e | e
      · obtain ⟨i, -, hi⟩ := List.mem_map.mp e
        rcases hpath _ hκ with h' | h'
        · have := sl_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
        · have := sl_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
      · have := List.count_pos_iff.mpr e
        rcases hpath _ hκ with h' | h' <;> (have := List.count_pos_iff.mpr h'; omega)
    · have hpre : r.slHubPre d = r.slTy d := by unfold Record.slHubPre; rw [hs]; rfl
      have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
          (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
      rw [hpre, hty]
      have hc : r.graph.sbCname (r.graph.sbQ d) ∈ (r.sbParts d).vy.1.2.cornerNames :=
        List.count_pos_iff.mp (by rw [hcnt.2 hcy]; omega)
      exact RTree.ritems_sbSubstCorner_new _ _ _ hc it hit
  · -- the graft at `P_x`
    have hgh : r.slGh d = (r.sbParts d).xg := by unfold Record.slGh; rw [hs]; rfl
    rw [hgh] at hit hk
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have hk' := (xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)).subset hk
    refine ⟨rr_of fun κ hκ e => ?_, ?_⟩
    · subst e
      rcases List.mem_cons.mp hk' with e | e
      · rcases hpath _ hκ with h' | h'
        · have := sl_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
        · have := sl_seg_lt hI h (κ := it.key) (by have := List.count_pos_iff.mpr h'; omega); omega
      · have := List.count_pos_iff.mpr e
        rcases hpath _ hκ with h' | h' <;> (have := List.count_pos_iff.mpr h'; omega)
    · have hpre : r.slHubPre d = r.slTx d := by unfold Record.slHubPre; rw [hs]; rfl
      have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
          (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
      rw [hpre, htx]
      have hc : r.graph.sbCname (r.graph.sbP d) ∈ (r.sbParts d).vx.1.2.cornerNames :=
        List.count_pos_iff.mp (by rw [hcnt.1 hcx]; omega)
      exact RTree.ritems_sbSubstCorner_new _ _ _ hc it hit

omit hI h in
/-- **The keys of the items of the graft of the hub**: keys of hanging trees of the hub's side of the bigon, or
fresh keys from `2b` on. -/
theorem sl_gh_keys : ∀ it ∈ (r.slGh d).ritems, 2 * r.sbKeyBound ≤ it.key ∨
    (r.graph.slSide d = true ∧ it.key ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)) ∨
    (r.graph.slSide d = false ∧ it.key ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  intro it hit
  set b := r.sbKeyBound
  have hk := RTree.key_mem_keys_of_ritems _ it hit
  cases hs : r.graph.slSide d
  · have hgh : r.slGh d = (r.sbParts d).yg := by unfold Record.slGh; rw [hs]; rfl
    rw [hgh] at hk
    set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
    have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
    rcases List.mem_append.mp (hyg.subset hk) with e | e
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp e
      exact Or.inl (by omega)
    · exact Or.inr (Or.inr ⟨rfl, e⟩)
  · have hgh : r.slGh d = (r.sbParts d).xg := by unfold Record.slGh; rw [hs]; rfl
    rw [hgh] at hk
    rcases List.mem_cons.mp ((xgR_keys_subperm (2 * b) (r.sbParts d).sI.1
      ((r.sbParts d).J ++ (r.sbParts d).I)).subset hk) with e | e
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨rfl, e⟩)

end Shape

end Record

end SymPlGH.Paper.Section14Record
