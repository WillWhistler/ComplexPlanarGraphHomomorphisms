module

public import SymPlGH.Paper.Section14RecordMoveShadedInvKeys
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxTree

/-!
# The keys of the two ends of the shaded doubled leaf before their normal forms (proof of Lemma 14.23)

The keys of the record, by parts: the other vertex trees, the surviving hanging trees, the trees of `x` and `y`, the
trees of the left and of the right side of the bigon (`sl_box_key_parts`). The tree of `x` before its normal form has keys
of the old tree of `x`, keys of it moved by `b`, the key `2b` and keys of the left side; that of `y` keys of the old
tree of `y`, keys of it moved by `b`, keys from `2b + 1` on and keys of the right side. So the two trees have no key in
common (`sl_tx_ty_disjoint`), the closed tree of the leaf has distinct keys (`sl_tu₀_nodup`), and the crossings that
the normal forms remove on the keys of the closed tree are its own removed crossings (`sl_stubs_filter`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {r : Record} {d : ℕ}

namespace Record

/-- **The keys of the record before the shaded doubled leaf, by parts.** -/
theorem sl_box_keys_perm (h : SLShape r d) : (r.rtrees.flatMap RTree.keys).Perm (sbOtherVKeys r d ++
    sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
    rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  rw [rtrees_keys]
  have hv := flatMap_perm_two r.vertexTrees (fun v => v.2.keys) (0, .equality .nil) h.ix_lt h.iy_lt h.ix_ne
  have hs : (r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys).Perm
      (sbOtherSKeys r d ++ (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
        rightKeys ((r.sbParts d).J ++ (r.sbParts d).I))) := by
    have h₁ := ((List.filter_append_perm (fun s : ℕ × List (Bool × RTree) => ubKeep r.graph d s.1)
      r.stretches).flatMap_right fun s => s.2.flatMap fun f => f.2.keys).symm
    rw [List.flatMap_append] at h₁
    refine h₁.trans (List.Perm.append_left _ ?_)
    have e : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
        ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).flatMap fun f => f.2.keys := by
      rw [List.flatMap_assoc]
    rw [e]
    exact (h.removed.flatMap_right _).trans (leftRight_perm _)
  refine (hv.append hs).trans (perm_of_count fun x => ?_)
  simp only [sbOtherVKeys, Record.sbX, Record.sbY, List.count_append]
  omega

/-- The old keys, by parts, are distinct and below the bound. -/
theorem sl_box_key_parts (hI : RunInv K r) (h : SLShape r d) : (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++
    (r.sbY d).keys ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
      rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup ∧
    ∀ κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I),
      κ < r.sbKeyBound := by
  have hp := sl_box_keys_perm h
  refine ⟨hp.nodup_iff.mp hI.keysNodup, fun κ hκ => ?_⟩
  obtain ⟨t, ht, hκt⟩ := List.mem_flatMap.mp (hp.symm.subset hκ)
  exact r.keys_lt_sbKeyBound t ht κ hκt

end Record

/-! ## Keys of the parts -/

theorem keys_substCorner_mem {k : ℕ} {s t : RTree} {κ : ℕ} (h : κ ∈ (RTree.sbSubstCorner k s t).keys) :
    κ ∈ t.keys ∨ κ ∈ s.keys := by
  have hc := RTree.keys_count_substCorner k s t κ
  rw [← List.count_pos_iff] at h
  by_cases h₁ : 0 < t.keys.count κ
  · exact Or.inl (List.count_pos_iff.mp h₁)
  · right
    apply List.count_pos_iff.mp
    by_contra h₂
    have : s.keys.count κ = 0 := by omega
    rw [this, mul_zero] at hc
    omega

theorem keys_closedWith (t g : RTree) : (closedWith t g).keys = t.keys ++ g.keys := by
  simp [closedWith, RTree.keys, RForest.keys]

theorem nodup_reroot_keys {b : ℕ} {X l₁ l₂ A : List ℕ} (hX : X.Nodup) (hlt : ∀ κ ∈ X, κ < b)
    (h₁ : X.Perm (l₁ ++ l₂)) (h₂ : A.Perm (l₁ ++ l₂.map (b + ·))) :
    A.Nodup ∧ ∀ κ ∈ A, κ ∈ X ∨ (b ≤ κ ∧ κ - b ∈ X) := by
  have hnd : (l₁ ++ l₂).Nodup := h₁.nodup_iff.mp hX
  refine ⟨h₂.nodup_iff.mpr ?_, fun κ hκ => ?_⟩
  · rw [List.nodup_append] at hnd ⊢
    refine ⟨hnd.1, (List.nodup_map_iff fun a b h => by simpa using h).mpr hnd.2.1, ?_⟩
    intro a ha c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    have : a < b := hlt a (h₁.symm.subset (List.mem_append_left _ ha))
    omega
  · rcases List.mem_append.mp (h₂.subset hκ) with h | h
    · exact Or.inl (h₁.symm.subset (List.mem_append_left _ h))
    · obtain ⟨κ', hκ', rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨by omega, by simpa using h₁.symm.subset (List.mem_append_right _ hκ')⟩

namespace Record

section Keys

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

theorem sl_vx_keys : (r.sbParts d).vx.1.2.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).vx.1.2.keys, κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).ix
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) h.rootX
  refine nodup_reroot_keys (X := (r.sbX d).keys) ?_ (fun κ hκ => hlt κ (by simp [hκ])) h₁ h₂
  exact ((List.nodup_append.mp hnd).1 |> List.nodup_append.mp).1 |> List.nodup_append.mp |>.1 |>
    List.nodup_append.mp |>.2.1

theorem sl_vy_keys : (r.sbParts d).vy.1.2.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).vy.1.2.keys, κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph r.sbKeyBound (r.vertexTrees.getD (r.sbParts d).iy
    (0, .equality .nil)) (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbQ d))) h.rootY
  refine nodup_reroot_keys (X := (r.sbY d).keys) ?_ (fun κ hκ => hlt κ (by simp [hκ])) h₁ h₂
  exact ((List.nodup_append.mp hnd).1 |> List.nodup_append.mp).1 |> List.nodup_append.mp |>.2.1

theorem sl_xg_keys : (r.sbParts d).xg.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).xg.keys, κ = 2 * r.sbKeyBound ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  have hxg := xgR_keys_subperm (2 * r.sbKeyBound) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hL : (leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup :=
    ((List.nodup_append.mp hnd).1 |> List.nodup_append.mp).2.1
  have hc : (2 * r.sbKeyBound :: leftKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, hL⟩
    have := hlt _ (by simp only [List.mem_append]; exact Or.inl (Or.inr hm))
    omega
  refine ⟨(by obtain ⟨l, hp, hs⟩ := hxg; exact hp.nodup_iff.mp (hs.nodup hc)), fun κ hκ => List.mem_cons.mp (List.Subperm.subset hxg hκ)⟩

theorem sl_yg_keys : (r.sbParts d).yg.keys.Nodup ∧
    ∀ κ ∈ (r.sbParts d).yg.keys, (2 * r.sbKeyBound + 1 ≤ κ ∧ κ < 2 * r.sbKeyBound + 1 + (r.sbParts d).sL.1.length) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  set ks := (List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i with hks
  have hyg := ygR_keys_subperm ((r.sbParts d).J ++ (r.sbParts d).I) ks (r.sbParts d).sL.1 (by simp [hks])
  have hR : (rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := (List.nodup_append.mp hnd).2.1
  have hc : (ks ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup := by
    refine List.nodup_append.mpr ⟨?_, hR, ?_⟩
    · exact (List.nodup_range).map fun a b e => by simpa using e
    · intro a ha c hc e
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      have := hlt c (by simp [hc])
      omega
  refine ⟨(by obtain ⟨l, hp, hs⟩ := hyg; exact hp.nodup_iff.mp (hs.nodup hc)), fun κ hκ => ?_⟩
  rcases List.mem_append.mp (List.Subperm.subset hyg hκ) with h' | h'
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h'
    exact Or.inl ⟨by omega, by have := List.mem_range.mp hi; omega⟩
  · exact Or.inr h'

/-- **The trees of the two ends before their normal forms have no key in common.** -/
theorem sl_tx_ty_disjoint : ∀ κ ∈ (r.slTx d).keys, κ ∉ (r.slTy d).keys := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  have cx : ∀ κ ∈ (r.slTx d).keys, κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨
      κ = 2 * r.sbKeyBound ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro κ hκ
    have hv := (sl_vx_keys hI h).2 κ
    have hg := (sl_xg_keys hI h).2 κ
    unfold Record.slTx at hκ
    split at hκ
    · rw [keys_closedWith] at hκ
      rcases List.mem_append.mp hκ with h' | h'
      · rcases hv h' with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · rcases hg h' with a | a
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr a))
    · rcases keys_substCorner_mem hκ with h' | h'
      · rcases hv h' with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · rcases hg h' with a | a
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr a))
  have cy : ∀ κ ∈ (r.slTy d).keys, κ ∈ (r.sbY d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbY d).keys) ∨
      2 * r.sbKeyBound + 1 ≤ κ ∨ κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro κ hκ
    have hv := (sl_vy_keys hI h).2 κ
    have hg := (sl_yg_keys hI h).2 κ
    unfold Record.slTy at hκ
    split at hκ
    · rw [keys_closedWith] at hκ
      rcases List.mem_append.mp hκ with h' | h'
      · rcases hv h' with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · rcases hg h' with a | a
        · exact Or.inr (Or.inr (Or.inl a.1))
        · exact Or.inr (Or.inr (Or.inr a))
    · rcases keys_substCorner_mem hκ with h' | h'
      · rcases hv h' with a | a
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
      · rcases hg h' with a | a
        · exact Or.inr (Or.inr (Or.inl a.1))
        · exact Or.inr (Or.inr (Or.inr a))
  intro κ hx hy
  set b := r.sbKeyBound
  have n₁ := List.nodup_iff_count_le_one.mp hnd κ
  have n₂ := List.nodup_iff_count_le_one.mp hnd (κ - b)
  have lt : ∀ x, 0 < (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).count x →
      x < b := fun x hc => hlt x (List.count_pos_iff.mp hc)
  have l₁ := lt κ
  have l₂ := lt (κ - b)
  simp only [List.count_append] at n₁ n₂ l₁ l₂
  rcases cx κ hx with a | a | a | a <;> rcases cy κ hy with c | c | c | c <;>
    first
    | (have a' := List.count_pos_iff.mpr a; have c' := List.count_pos_iff.mpr c; omega)
    | (have a' := List.count_pos_iff.mpr a; have c' := List.count_pos_iff.mpr c.2; omega)
    | (have a' := List.count_pos_iff.mpr a.2; have c' := List.count_pos_iff.mpr c; omega)
    | (have a' := List.count_pos_iff.mpr a.2; have c' := List.count_pos_iff.mpr c.2; omega)
    | (have a' := List.count_pos_iff.mpr a; omega)
    | (have a' := List.count_pos_iff.mpr a.2; omega)
    | (have c' := List.count_pos_iff.mpr c; omega)
    | (have c' := List.count_pos_iff.mpr c.2; omega)
    | omega

omit hI h in
theorem disj_nodup_append {A B : List ℕ} (hA : A.Nodup) (hB : B.Nodup) (h : ∀ κ ∈ A, κ ∉ B) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun a ha b hb e => h a ha (e ▸ hb)⟩

/-- The closed tree at `x` before its normal form has distinct keys. -/
theorem sl_tx_nodup (hc : r.graph.slClosedX d = true) : (r.slTx d).keys.Nodup := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  unfold Record.slTx
  rw [if_pos hc, keys_closedWith]
  refine disj_nodup_append (sl_vx_keys hI h).1 (sl_xg_keys hI h).1 fun κ hv hg => ?_
  set b := r.sbKeyBound
  have dXL : ∀ x ∈ (r.sbX d).keys, x ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro x hx hl
    have h₁ := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    exact h₁ x (by simp [hx]) x hl rfl
  rcases (sl_vx_keys hI h).2 κ hv with a | a <;> rcases (sl_xg_keys hI h).2 κ hg with c | c
  · have := hlt κ (by simp [a]); omega
  · exact dXL κ a c
  · have := hlt (κ - b) (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr a.2)))); omega
  · have := hlt κ (by simp [c]); omega

/-- The closed tree at `y` before its normal form has distinct keys. -/
theorem sl_ty_nodup (hc : r.graph.slClosedY d = true) : (r.slTy d).keys.Nodup := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  unfold Record.slTy
  rw [if_pos hc, keys_closedWith]
  refine disj_nodup_append (sl_vy_keys hI h).1 (sl_yg_keys hI h).1 fun κ hv hg => ?_
  set b := r.sbKeyBound
  have dYR : ∀ x ∈ (r.sbY d).keys, x ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro x hx hl
    have h₁ := (List.nodup_append.mp hnd).2.2
    exact h₁ x (by simp [hx]) x hl rfl
  rcases (sl_vy_keys hI h).2 κ hv with a | a <;> rcases (sl_yg_keys hI h).2 κ hg with c | c
  · have := hlt κ (by simp [a]); omega
  · exact dYR κ a c
  · have := hlt (κ - b) (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr a.2))); omega
  · have := hlt κ (by simp [c]); omega

omit hI h in
/-- The removed crossings of the two normal forms: those of the tree at `x`, then those of the tree at `y`. -/
theorem sl_stubs_eq : r.slStubs d = (r.slTx d).deadCross ++ (r.slTy d).deadCross := by
  unfold Record.slStubs SBParts.steps
  rw [stubs_append, Record.slParts_nx, Record.slParts_ny, RTree.stubs_norm, RTree.stubs_norm]

omit hI h in
theorem filter_deadCross_self (t : RTree) :
    t.deadCross.filter (fun x => decide (x.1 ∈ t.keys)) = t.deadCross :=
  List.filter_eq_self.mpr fun x hx => by simpa using RTree.deadCross_key t hx

omit hI h in
theorem filter_deadCross_none (t u : RTree) (h : ∀ κ ∈ u.keys, κ ∉ t.keys) :
    u.deadCross.filter (fun x => decide (x.1 ∈ t.keys)) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx => by simpa using h _ (RTree.deadCross_key u hx)

/-- On the shore `L`, the removed crossings on the keys of the tree at `x` are its own. -/
theorem sl_stubs_filter_x : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTx d).keys)) = (r.slTx d).deadCross := by
  rw [sl_stubs_eq, List.filter_append, filter_deadCross_self, filter_deadCross_none _ _
    fun κ hy hx => sl_tx_ty_disjoint hI h κ hx hy, List.append_nil]

/-- On the shore `R`, the removed crossings on the keys of the tree at `y` are its own. -/
theorem sl_stubs_filter_y : (r.slStubs d).filter (fun x => decide (x.1 ∈ (r.slTy d).keys)) = (r.slTy d).deadCross := by
  rw [sl_stubs_eq, List.filter_append, filter_deadCross_self, filter_deadCross_none _ _
    fun κ hx hy => sl_tx_ty_disjoint hI h κ hx hy, List.nil_append]

end Keys

end Record

end SymPlGH.Paper.Section14Record
