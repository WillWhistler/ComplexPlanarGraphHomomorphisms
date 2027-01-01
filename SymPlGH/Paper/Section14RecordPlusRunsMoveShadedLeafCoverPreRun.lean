module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafCoverPreDefs
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeys

/-!
# The normal forms of the shaded doubled leaf are a run of steps (proof of Lemma 14.23, `Trees`)

Before its normal forms the shaded doubled leaf has the trees `Record.slTx` and `Record.slTy` at the two ends of the
bigon: at a closed end the closed tree of the re-rooted tree and its graft, at the other end the re-rooted tree with the
graft in place of its corner in the bigon. Either way the keys of the tree are those of the re-rooted tree and of the
graft (`Record.sl_tx_keys`, `Record.sl_ty_keys`). With the other vertex trees and the surviving hanging trees they are
the trees `Record.slPreTrees`, whose keys are distinct and below the first fresh key (`Record.slPre_keys`); the normal
form of `slTx`, then that of `slTy`, is a run of steps with the removals from the state of these trees to the state of
the trees `sbTreesWith d nx ny` (`Record.sl_runD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

namespace Record

variable {r : Record} {d : ℕ}

/-! ## The trees with given trees at the two ends -/

section Shape

variable (h : SLShape r d)
include h

theorem slTreesWith_getElem_x (u w : RTree) (hx : (r.sbParts d).ix < (r.sbTreesWith d u w).length) :
    (r.sbTreesWith d u w)[(r.sbParts d).ix] = u := by
  have e : (r.sbTreesWith d u w)[(r.sbParts d).ix]? = some u := by
    unfold sbTreesWith
    rw [List.getElem?_append_left (by simpa using h.ix_lt), List.getElem?_map, List.getElem?_set_ne h.ix_ne.symm,
      List.getElem?_set_self h.ix_lt]
    rfl
  exact Option.some.inj ((List.getElem?_eq_getElem hx).symm.trans e)

theorem slTreesWith_getElem_y (u w : RTree) (hy : (r.sbParts d).iy < (r.sbTreesWith d u w).length) :
    (r.sbTreesWith d u w)[(r.sbParts d).iy] = w := by
  have e : (r.sbTreesWith d u w)[(r.sbParts d).iy]? = some w := by
    unfold sbTreesWith
    rw [List.getElem?_append_left (by simpa using h.iy_lt), List.getElem?_map,
      List.getElem?_set_self (by simpa using h.iy_lt)]
    rfl
  exact Option.some.inj ((List.getElem?_eq_getElem hy).symm.trans e)

theorem slTreesWith_ix_lt (u w : RTree) : (r.sbParts d).ix < (r.sbTreesWith d u w).length := by
  have := h.ix_lt
  unfold sbTreesWith; simp; omega

theorem slTreesWith_iy_lt (u w : RTree) : (r.sbParts d).iy < (r.sbTreesWith d u w).length := by
  have := h.iy_lt
  unfold sbTreesWith; simp; omega

theorem slTreesWith_set_x (u w u' : RTree) :
    (r.sbTreesWith d u w).set (r.sbParts d).ix u' = r.sbTreesWith d u' w := by
  unfold sbTreesWith
  rw [List.set_append_left _ _ (by simpa using h.ix_lt)]
  congr 1
  have e := List.map_set (f := Prod.snd)
    (l := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, w)) (i := (r.sbParts d).ix) (a := ((r.sbParts d).vx.1.1, u'))
  simp only at e
  rw [← e, List.set_comm _ _ h.ix_ne.symm, List.set_set]

theorem slTreesWith_set_y (u w w' : RTree) :
    (r.sbTreesWith d u w).set (r.sbParts d).iy w' = r.sbTreesWith d u w' := by
  unfold sbTreesWith
  rw [List.set_append_left _ _ (by simpa using h.iy_lt)]
  congr 1
  have e := List.map_set (f := Prod.snd)
    (l := (r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy
      ((r.sbParts d).vy.1.1, w)) (i := (r.sbParts d).iy) (a := ((r.sbParts d).vy.1.1, w'))
  simp only at e
  rw [← e, List.set_set]

/-- **The keys of the trees with `u` at `x` and `w` at `y`, by parts.** -/
theorem slTreesWith_keys_perm (u w : RTree) :
    ((r.sbTreesWith d u w).flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++ u.keys ++ w.keys) := by
  set V := r.vertexTrees
  set V' := (V.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, u)).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, w)
    with hV'
  have hl : V'.length = V.length := by simp [hV']
  have hv := flatMap_perm_two V' (fun v => v.2.keys) (0, .equality .nil) (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have hgx : V'.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, u) := by
    rw [hV', list_getD_set_ne _ _ _ h.ix_ne.symm, List.getD_eq_getElem _ _ (by simpa using h.ix_lt),
      List.getElem_set_self]
  have hgy : V'.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, w) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using h.iy_lt), List.getElem_set_self]
  have hgo : ∀ k, k ≠ (r.sbParts d).ix → k ≠ (r.sbParts d).iy →
      V'.getD k (0, .equality .nil) = V.getD k (0, .equality .nil) := by
    intro k h₁ h₂
    rw [hV', list_getD_set_ne _ _ _ (Ne.symm h₂), list_getD_set_ne _ _ _ (Ne.symm h₁)]
  have ho : (((List.range V'.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
      fun k => V'.getD k (0, .equality .nil)).flatMap (fun v => v.2.keys) = sbOtherVKeys r d := by
    rw [hl, sbOtherVKeys]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact hgo k hk.2.1 hk.2.2
  rw [hgx, hgy, ho] at hv
  have e₁ : (V'.map Prod.snd).flatMap RTree.keys = V'.flatMap fun v => v.2.keys := by simp [List.flatMap_map]
  have e₂ : ((r.stretches.filter fun s => ubKeep r.graph d s.1).flatMap fun s => s.2.map Prod.snd).flatMap
      RTree.keys = sbOtherSKeys r d := by simp [sbOtherSKeys, List.flatMap_assoc, List.flatMap_map]
  unfold sbTreesWith
  rw [List.flatMap_append, e₁, e₂]
  refine (hv.append_right _).trans (List.perm_iff_count.mpr fun x => ?_)
  simp only [List.count_append]
  omega

end Shape

/-! ## The keys of the trees at the two ends -/

section Keys

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
include hI h

/-- **The keys of a tree made of the re-rooted tree at `x` and its graft**: distinct, and each a key of the old tree
of `x`, one moved by `b`, the key `2b` or a key of a tree of the left side. -/
theorem sl_x_keys_of {T : RTree}
    (hcount : ∀ κ, T.keys.count κ = (r.sbParts d).vx.1.2.keys.count κ + (r.sbParts d).xg.keys.count κ) :
    T.keys.Nodup ∧ ∀ κ ∈ T.keys,
      κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨ κ = 2 * r.sbKeyBound ∨
        κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI h
  set b := r.sbKeyBound
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX
  have hvx : (r.sbParts d).vx = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := rfl
  rw [← hvx] at h₂
  have hX : (r.sbX d).keys = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := rfl
  rw [← hX] at h₁
  have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hxg' : (r.sbParts d).xg = xgR (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [← hxg'] at hxg
  have mem : ∀ κ, κ ∈ T.keys ↔ κ ∈ (r.sbParts d).vx.1.2.keys ∨ κ ∈ (r.sbParts d).xg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, h₂.count_eq, List.count_append, count_map_add]
    have c₁ := h₁.count_eq κ
    have c₁' := h₁.count_eq (κ - b)
    have cg := hxg.count_le κ
    rw [List.count_cons] at cg
    have n₁ := List.nodup_iff_count_le_one.mp hnd κ
    have n₂ := List.nodup_iff_count_le_one.mp hnd (κ - b)
    have lt₁ : 0 < (r.sbX d).keys.count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc)))))
    have lt₂ : 0 < (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inr (List.count_pos_iff.mp hc)))
    have lt₃ : 0 < (r.sbX d).keys.count (κ - b) → κ - b < b := fun hc =>
      hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc)))))
    simp only [List.count_append] at c₁ c₁' n₁ n₂
    by_cases hb : b ≤ κ
    · simp only [hb, ↓reduceIte]
      split_ifs at cg with hk
      · have := beq_iff_eq.mp hk
        omega
      · omega
    · simp only [hb, ↓reduceIte]
      split_ifs at cg with hk
      · have := beq_iff_eq.mp hk
        omega
      · omega
  · rcases (mem κ).mp hκ with hv | hg
    · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
      · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
      · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
        exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
    · rcases List.mem_cons.mp (hxg.subset hg) with rfl | h'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr h'))

/-- **The keys of a tree made of the re-rooted tree at `y` and its graft**: distinct, and each a key of the old tree
of `y`, one moved by `b`, a key of the graft from `2b + 1` on, or a key of a tree of the right side. -/
theorem sl_y_keys_of {T : RTree}
    (hcount : ∀ κ, T.keys.count κ = (r.sbParts d).vy.1.2.keys.count κ + (r.sbParts d).yg.keys.count κ) :
    T.keys.Nodup ∧ ∀ κ ∈ T.keys,
      κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) ∨
        (2 * r.sbKeyBound + 1 ≤ κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨
        κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI h
  set b := r.sbKeyBound
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY
  have hvy : (r.sbParts d).vy = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) := rfl
  rw [← hvy] at h₂
  have hY : (r.sbY d).keys = (r.vertexTrees.getD (r.sbParts d).iy (0, .equality .nil)).2.keys := rfl
  rw [← hY] at h₁
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * b + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hyg' : (r.sbParts d).yg = ygR ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 := rfl
  rw [← hyg'] at hyg
  have hksn : ks.Nodup := List.nodup_range.map fun i j hij => by simpa using hij
  have hksm : ∀ κ, 0 < ks.count κ → 2 * b + 1 ≤ κ ∧ κ < 2 * b + 1 + (r.sbParts d).sL.1.length := by
    intro κ hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp hc)
    have := List.mem_range.mp hi
    omega
  have mem : ∀ κ, κ ∈ T.keys ↔ κ ∈ (r.sbParts d).vy.1.2.keys ∨ κ ∈ (r.sbParts d).yg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, h₂.count_eq, List.count_append, count_map_add]
    have c₁ := h₁.count_eq κ
    have c₁' := h₁.count_eq (κ - b)
    have cg := hyg.count_le κ
    rw [List.count_append] at cg
    have kk := List.nodup_iff_count_le_one.mp hksn κ
    have km := hksm κ
    have n₁ := List.nodup_iff_count_le_one.mp hnd κ
    have n₂ := List.nodup_iff_count_le_one.mp hnd (κ - b)
    have lt₁ : 0 < (r.sbY d).keys.count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc))))
    have lt₂ : 0 < (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count κ → κ < b := fun hc =>
      hlt κ (by simp only [List.mem_append]; exact Or.inr (List.count_pos_iff.mp hc))
    have lt₃ : 0 < (r.sbY d).keys.count (κ - b) → κ - b < b := fun hc =>
      hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr (List.count_pos_iff.mp hc))))
    simp only [List.count_append] at c₁ c₁' n₁ n₂
    by_cases hb : b ≤ κ
    · simp only [hb, ↓reduceIte]; omega
    · simp only [hb, ↓reduceIte]; omega
  · rcases (mem κ).mp hκ with hv | hg
    · rcases List.mem_append.mp (h₂.subset hv) with h' | h'
      · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h'))
      · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h'
        exact Or.inr (Or.inl ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩)
    · rcases List.mem_append.mp (hyg.subset hg) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (hksm κ (List.count_pos_iff.mpr h'))))
      · exact Or.inr (Or.inr (Or.inr h'))

omit hI h in
theorem closedWith_keys_count (t g : RTree) (κ : ℕ) :
    (closedWith t g).keys.count κ = t.keys.count κ + g.keys.count κ := by
  simp [closedWith, RTree.keys, RForest.keys, List.count_append]

/-- **The keys of the tree at `x` before its normal form.** -/
theorem sl_tx_keys (hcP : r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) :
    (r.slTx d).keys.Nodup ∧ ∀ κ ∈ (r.slTx d).keys,
      κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨ κ = 2 * r.sbKeyBound ∨
        κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  refine sl_x_keys_of hI h fun κ => ?_
  unfold Record.slTx
  split
  · exact closedWith_keys_count _ _ κ
  · rename_i hc
    rw [RTree.keys_count_substCorner, hcP (by simpa using hc), one_mul]

/-- **The keys of the tree at `y` before its normal form.** -/
theorem sl_ty_keys (hcQ : r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) :
    (r.slTy d).keys.Nodup ∧ ∀ κ ∈ (r.slTy d).keys,
      κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) ∨
        (2 * r.sbKeyBound + 1 ≤ κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨
        κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  refine sl_y_keys_of hI h fun κ => ?_
  unfold Record.slTy
  split
  · exact closedWith_keys_count _ _ κ
  · rename_i hc
    rw [RTree.keys_count_substCorner, hcQ (by simpa using hc), one_mul]

end Keys

/-! ## The run of the normal forms -/

section Run

variable {K : RecordKit} (hI : RunInv K r) (h : SLShape r d)
  (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
include hI h hcnt

/-- **The keys of the trees before the normal forms are distinct and below the first fresh key.** -/
theorem slPre_keys : ((r.slPreTrees d).flatMap RTree.keys).Nodup ∧
    ∀ κ ∈ (r.slPreTrees d).flatMap RTree.keys, κ < (r.sbS₀ d).2 := by
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sl_tx_keys hI h hcnt.1
  obtain ⟨hYn, hYm⟩ := sl_ty_keys hI h hcnt.2
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine hlt κ ?_
    simp only [List.mem_append]
    tauto
  have hp := slTreesWith_keys_perm h (r.slTx d) (r.slTy d)
  refine ⟨hp.nodup_iff.mpr (keys_assemble (F₁ := F₀) hnd hlt (by omega) le_rfl hXn hYn
    (fun κ hκ => ?_) (fun κ hκ => ?_)), fun κ hκ => ?_⟩
  · rcases hXm κ hκ with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · rcases hYm κ hκ with h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
  · have hm := hp.subset hκ
    simp only [List.mem_append] at hm
    show κ < F₀
    rcases hm with ((hm | hm) | hm) | hm
    · have := hlt κ (by simp [hm]); omega
    · have := hlt κ (by simp [hm]); omega
    · rcases hXm κ hm with h' | h' | h' | h'
      · have := hlt' κ (Or.inl h'); omega
      · have := hlt' _ (Or.inl h'.2); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
    · rcases hYm κ hm with h' | h' | h' | h'
      · have := hlt' κ (Or.inr (Or.inl h')); omega
      · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega

/-- **The two normal forms of the shaded doubled leaf are a run of steps with the removals**, from the state of the
trees before them to the state of the trees with the two normal forms at the two ends. -/
theorem sl_runD : NRunD (r.slStepsT d) (treesState (r.slPreTrees d) (r.sbS₀ d))
    (treesState (r.sbTreesWith d (r.slParts d).nx.1 (r.slParts d).ny.1) (r.slParts d).ny.2.1) := by
  obtain ⟨hnd, hlt⟩ := slPre_keys hI h hcnt
  obtain ⟨hold, holt⟩ := sl_old_parts hI h
  obtain ⟨hXn, hXm⟩ := sl_tx_keys hI h hcnt.1
  obtain ⟨hYn, hYm⟩ := sl_ty_keys hI h hcnt.2
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hix := slTreesWith_ix_lt h (r.slTx d) (r.slTy d)
  obtain ⟨hr₁, hko₁⟩ := norm_runD_at (r.slPreTrees d) (r.sbParts d).ix hix (r.sbS₀ d) hnd hlt
  have hgx : (r.slPreTrees d)[(r.sbParts d).ix] = r.slTx d := slTreesWith_getElem_x h _ _ hix
  simp only [hgx] at hr₁ hko₁
  have hnx : (r.slParts d).nx = (r.slTx d).norm (r.sbS₀ d) := Record.slParts_nx r d
  rw [show (r.slPreTrees d).set (r.sbParts d).ix ((r.slTx d).norm (r.sbS₀ d)).1 =
    r.sbTreesWith d (r.slParts d).nx.1 (r.slTy d) from by rw [hnx]; exact slTreesWith_set_x h _ _ _] at hr₁
  rw [← hnx] at hr₁ hko₁
  obtain ⟨nA, cA, hF₁⟩ := hko₁
  have hlt'' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine holt κ ?_
    simp only [List.mem_append]
    tauto
  have hp₁ := slTreesWith_keys_perm h (r.slParts d).nx.1 (r.slTy d)
  have hS₀ : (r.sbS₀ d).2 = F₀ := rfl
  rw [hS₀] at cA hF₁
  have hnd₁ : ((r.sbTreesWith d (r.slParts d).nx.1 (r.slTy d)).flatMap RTree.keys).Nodup :=
    hp₁.nodup_iff.mpr (keys_assemble (F₁ := (r.slParts d).nx.2.1.2) hold holt (by omega) hF₁ nA hYn
      (fun κ hκ => by
        rcases cA κ hκ with h' | h'
        · rcases hXm κ h' with h'' | h'' | h'' | h''
          · exact Or.inl h''
          · exact Or.inr (Or.inl h'')
          · exact Or.inr (Or.inr (Or.inl h''))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h'')))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h'))))
      (fun κ hκ => by
        rcases hYm κ hκ with h' | h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h')))))
  have hlt₁ : ∀ κ ∈ (r.sbTreesWith d (r.slParts d).nx.1 (r.slTy d)).flatMap RTree.keys,
      κ < (r.slParts d).nx.2.1.2 := by
    intro κ hκ
    have hm := hp₁.subset hκ
    simp only [List.mem_append] at hm
    rcases hm with ((hm | hm) | hm) | hm
    · have := holt κ (by simp [hm]); omega
    · have := holt κ (by simp [hm]); omega
    · rcases cA κ hm with h' | h'
      · rcases hXm κ h' with h'' | h'' | h'' | h''
        · have := hlt'' κ (Or.inl h''); omega
        · have := hlt'' _ (Or.inl h''.2); omega
        · omega
        · have := hlt'' κ (Or.inr (Or.inr (Or.inl h''))); omega
      · exact h'.2
    · rcases hYm κ hm with h' | h' | h' | h'
      · have := hlt'' κ (Or.inr (Or.inl h')); omega
      · have := hlt'' _ (Or.inr (Or.inl h'.2)); omega
      · omega
      · have := hlt'' κ (Or.inr (Or.inr (Or.inr h'))); omega
  have hiy := slTreesWith_iy_lt h (r.slParts d).nx.1 (r.slTy d)
  obtain ⟨hr₂, -⟩ := norm_runD_at _ (r.sbParts d).iy hiy (r.slParts d).nx.2.1 hnd₁ hlt₁
  have hgy : (r.sbTreesWith d (r.slParts d).nx.1 (r.slTy d))[(r.sbParts d).iy] = r.slTy d :=
    slTreesWith_getElem_y h _ _ hiy
  simp only [hgy] at hr₂
  rw [slTreesWith_set_y h, ← Record.slParts_ny] at hr₂
  exact NRunD.append hr₁ hr₂

end Run

end Record

end SymPlGH.Paper.Section14Record
