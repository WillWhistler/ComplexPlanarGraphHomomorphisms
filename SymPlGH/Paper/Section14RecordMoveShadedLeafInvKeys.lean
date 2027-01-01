module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvFaces
public import SymPlGH.Paper.Section14RecordMoveShadedLeafShape
public import SymPlGH.Paper.Section14RecordMoveShadedLeafExtends
public import SymPlGH.Paper.Section14RecordMoveShadedInvKeys

/-!
# The shaded doubled leaf on records: the keys of the trees after the move (Lemma 14.9(b), proof of Lemma 14.23)

The keys of the trees of a record are distinct and lie below the bound `b` (`Record.sbKeyBound`). Away from the final
digon the trees after the shaded doubled leaf are the other vertex trees, the surviving hanging trees and the new
tree of the hub (`Record.sl_new_keys_perm`); the tree of the leaf is gone. The tree of the hub before its normal form
is its re-rooted tree with the graft in place of the corner of `P_x` or `Q_y`, met once (`Record.sl_pre_x_keys`,
`Record.sl_pre_y_keys`): its keys are keys of the old tree of the hub, keys moved by `b`, keys of the graft from `2b`
on, or keys of hanging trees of the bigon; the normal form keeps keys or writes fresh ones. So the keys after the
move are distinct (`shadedLeafOp_keysNodup`); in the final digon no tree is left.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **A list without one of its places, with that place**, is a permutation of the list. -/
theorem flatMap_eraseIdx_perm_sl {α β : Type} (g : α → List β) (dflt : α) :
    ∀ (l : List α) (j : ℕ), j < l.length → ((l.eraseIdx j).flatMap g ++ g (l.getD j dflt)).Perm (l.flatMap g)
  | [], _, h => by simp at h
  | x :: l, 0, _ => by simpa using List.perm_append_comm
  | x :: l, j + 1, h => by
    have ih := flatMap_eraseIdx_perm_sl g dflt l j (by simpa using h)
    simp only [List.eraseIdx_cons_succ, List.flatMap_cons, List.getD_cons_succ, List.append_assoc]
    exact ih.append_left _

namespace Record

variable {r : Record} {d : ℕ}

section Shape

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI in
/-- **The keys of the record before the move, by parts**: the other vertex trees, the surviving hanging trees, the
trees of `x` and `y`, the trees of the left side and of the right side of `J I`. -/
theorem sl_old_keys_perm : (r.rtrees.flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++
    (r.sbX d).keys ++ (r.sbY d).keys ++ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++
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
theorem sl_old_parts : (sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
    leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)).Nodup ∧
    ∀ κ ∈ sbOtherVKeys r d ++ sbOtherSKeys r d ++ (r.sbX d).keys ++ (r.sbY d).keys ++
      leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ++ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I),
      κ < r.sbKeyBound := by
  have hp := sl_old_keys_perm h
  refine ⟨hp.nodup_iff.mp hI.keysNodup, fun κ hκ => ?_⟩
  obtain ⟨t, ht, hκt⟩ := List.mem_flatMap.mp (hp.symm.subset hκ)
  exact r.keys_lt_sbKeyBound t ht κ hκt

/-- **The keys of the tree at `x` with the graft in place of the corner of `P_x`**: distinct, and each a key of the
old tree of `x`, one moved by `b`, the key `2b` or a key of a tree of the left side. -/
theorem sl_pre_x_keys (hcP : (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys.Nodup ∧
    ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2).keys,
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
  have hcount := RTree.keys_count_substCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg (r.sbParts d).vx.1.2
  rw [hcP] at hcount
  have mem : ∀ κ, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
      (r.sbParts d).vx.1.2).keys ↔ κ ∈ (r.sbParts d).vx.1.2.keys ∨ κ ∈ (r.sbParts d).xg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, one_mul, h₂.count_eq, List.count_append, count_map_add]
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

/-- **The keys of the tree at `y` with the graft in place of the corner of `Q_y`**: distinct, and each a key of the
old tree of `y`, one moved by `b`, a key of the graft from `2b + 1` on, or a key of a tree of the right side. -/
theorem sl_pre_y_keys (hcQ : (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1) :
    (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys.Nodup ∧
    ∀ κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2).keys,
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
  have hcount := RTree.keys_count_substCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg (r.sbParts d).vy.1.2
  rw [hcQ] at hcount
  have mem : ∀ κ, κ ∈ (RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
      (r.sbParts d).vy.1.2).keys ↔ κ ∈ (r.sbParts d).vy.1.2.keys ∨ κ ∈ (r.sbParts d).yg.keys := by
    intro κ
    rw [← List.count_pos_iff, hcount, ← List.count_pos_iff, ← List.count_pos_iff]
    omega
  refine ⟨?_, fun κ hκ => ?_⟩
  · rw [List.nodup_iff_count_le_one]
    intro κ
    rw [hcount, one_mul, h₂.count_eq, List.count_append, count_map_add]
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

omit hI in
/-- **The keys of the record after the move, by parts**: the other vertex trees, the surviving hanging trees and the
new tree of the hub, set at one end of the bigon, the other end erased. -/
theorem sl_new_keys_perm {r' : Record} {ih iu : ℕ}
    (hii : (ih = (r.sbParts d).ix ∧ iu = (r.sbParts d).iy) ∨ (ih = (r.sbParts d).iy ∧ iu = (r.sbParts d).ix))
    (v₀ : ℕ) (th : RTree)
    (hvt : r'.vertexTrees = ((r.vertexTrees.set ih (v₀, th)).eraseIdx iu).map
      fun v => (rankBelow (ubKeep r.graph d) v.1, v.2))
    (hst : r'.stretches = (r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)) :
    (r'.rtrees.flatMap RTree.keys).Perm (sbOtherVKeys r d ++ sbOtherSKeys r d ++ th.keys) := by
  rw [rtrees_keys, hvt, hst]
  set V := r.vertexTrees
  set V' := V.set ih (v₀, th) with hV'
  have hl : V'.length = V.length := by simp [hV']
  have hih : ih < V.length := by rcases hii with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [h.ix_lt, h.iy_lt]
  have hiu : iu < V.length := by rcases hii with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [h.iy_lt, h.ix_lt]
  have hne : ih ≠ iu := by rcases hii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h.ix_ne, h.ix_ne.symm]
  have hv := flatMap_perm_two V' (fun v => v.2.keys) (0, .equality .nil) (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have he := flatMap_eraseIdx_perm_sl (fun v : ℕ × RTree => v.2.keys) (0, .equality .nil) V' iu (hl ▸ hiu)
  have hgh : V'.getD ih (0, .equality .nil) = (v₀, th) := by
    rw [hV', List.getD_eq_getElem _ _ (by simpa using hih), List.getElem_set_self]
  have hgu : V'.getD iu (0, .equality .nil) = V.getD iu (0, .equality .nil) := by
    rw [hV', list_getD_set_ne _ _ _ hne]
  have hgo : ∀ k, k ≠ (r.sbParts d).ix → k ≠ (r.sbParts d).iy →
      V'.getD k (0, .equality .nil) = V.getD k (0, .equality .nil) := by
    intro k h₁ h₂
    rw [hV', list_getD_set_ne _ _ _ ?_]
    rcases hii with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Ne.symm h₁
    · exact Ne.symm h₂
  have ho : (((List.range V'.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
      fun k => V'.getD k (0, .equality .nil)).flatMap (fun v => v.2.keys) = sbOtherVKeys r d := by
    rw [hl, sbOtherVKeys]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact hgo k hk.2.1 hk.2.2
  rw [ho] at hv
  have e₁ : (((V'.eraseIdx iu).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2)).flatMap fun v => v.2.keys) =
      (V'.eraseIdx iu).flatMap fun v => v.2.keys := by simp [List.flatMap_map]
  have e₂ : (((r.stretches.filter fun s => ubKeep r.graph d s.1).map
      fun s => (rankBelow (ubKeep r.graph d) s.1, s.2)).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
      sbOtherSKeys r d := by simp [sbOtherSKeys, List.flatMap_map]
  rw [e₁, e₂]
  refine perm_of_count fun x => ?_
  have c₁ := he.count_eq x
  have c₂ := hv.count_eq x
  simp only [List.count_append] at c₁ c₂ ⊢
  rcases hii with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [hgh] at c₂; rw [hgu] at c₁ c₂; simp only at c₁ c₂; omega

end Shape

end Record

section Nodup

variable (ops : KitFormOps K Kt letters bank Gen) (test : Bool × RTree × WordProgram → Option ℕ)
  (scale : ℕ → ℕ) {r r' : Record} {d : ℕ}

theorem nodup_append_of_disj_sl {O H : List ℕ} (hO : O.Nodup) (hH : H.Nodup) (hd : ∀ κ ∈ H, κ ∉ O) :
    (O ++ H).Nodup :=
  List.nodup_append.mpr ⟨hO, hH, fun _ ha b hb e => hd b hb (e ▸ ha)⟩

/-- **The keys of the trees after the shaded doubled leaf are distinct.** -/
theorem shadedLeafOp_keysNodup (hI : RunInv K r) (hS : SLShape r d)
    (hcnt : (r.graph.slClosedX d = false →
      (r.sbParts d).vx.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbP d)) = 1) ∧
    (r.graph.slClosedY d = false →
      (r.sbParts d).vy.1.2.cornerNames.count (r.graph.sbCname (r.graph.sbQ d)) = 1))
    (h : shadedLeafOpAt ops test scale r d = some r') : (r'.rtrees.flatMap RTree.keys).Nodup := by
  obtain ⟨-, -, -, -, hc⟩ := shadedLeafOp_some ops test scale h
  rcases hc with ⟨-, -, hvt, hst, -⟩ | ⟨hfin, hvt, hst⟩
  · rw [Record.rtrees_keys, hvt, hst]; simp
  obtain ⟨hnd, hlt⟩ := Record.sl_old_parts hI hS
  set b := r.sbKeyBound
  set F₀ := 2 * b + 1 + (r.sbParts d).sL.1.length
  have hlt' : ∀ κ, κ ∈ (r.sbX d).keys ∨ κ ∈ (r.sbY d).keys ∨ κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∨
      κ ∈ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) → κ < b := by
    intro κ hκ
    refine hlt κ ?_
    simp only [List.mem_append]
    tauto
  have hO : (r.sbOtherVKeys d ++ r.sbOtherSKeys d).Nodup :=
    hnd.sublist (by simp only [List.append_assoc]; exact (List.sublist_append_left _ _).append_left _)
  have hOd : ∀ κ, κ ∈ r.sbOtherVKeys d ++ r.sbOtherSKeys d →
      κ < b ∧ κ ∉ (r.sbX d).keys ∧ κ ∉ (r.sbY d).keys ∧ κ ∉ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) ∧
        κ ∉ rightKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro κ hκ
    have hc := List.nodup_iff_count_le_one.mp hnd κ
    have hp := List.count_pos_iff.mpr hκ
    simp only [List.count_append] at hc hp
    refine ⟨hlt κ (by simp only [List.mem_append] at hκ ⊢; tauto), fun hm => ?_, fun hm => ?_, fun hm => ?_,
      fun hm => ?_⟩ <;> · have := List.count_pos_iff.mpr hm; omega
  have hok := Record.sl_norm_x hI d shadedKit₀ false
  have hkey : F₀ ≤ (r.slParts d).nx.2.1.2 := hok.keys
  cases hs : r.graph.slSide d
  · -- the leaf is `x`; the hub is `y`
    have hcy : r.graph.slClosedY d = false := by unfold DartCode.slClosedY; rw [hs, hfin]; rfl
    have hvt' : r'.vertexTrees = ((r.vertexTrees.set (r.sbParts d).iy ((r.sbParts d).vy.1.1, r.slHubTree d)).eraseIdx
        (r.sbParts d).ix).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2) := by
      rw [hvt]; simp [hs]
    refine (Record.sl_new_keys_perm hS (Or.inr ⟨rfl, rfl⟩) _ _ hvt' hst).nodup_iff.mpr ?_
    obtain ⟨hYn, hYm⟩ := Record.sl_pre_y_keys hI hS (hcnt.2 hcy)
    have hty : r.slTy d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbQ d)) (r.sbParts d).yg
        (r.sbParts d).vy.1.2 := by unfold Record.slTy; rw [hcy]; rfl
    have hYlt : ∀ κ ∈ (r.slTy d).keys, κ < (r.slParts d).nx.2.1.2 := by
      intro κ hκ
      rw [hty] at hκ
      rcases hYm κ hκ with h' | h' | h' | h'
      · have := hlt' κ (Or.inr (Or.inl h')); omega
      · have := hlt' _ (Or.inr (Or.inl h'.2)); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inr h'))); omega
    obtain ⟨nB, cB, -⟩ := RTree.norm_keys _ (r.slParts d).nx.2.1 (hty ▸ hYn) hYlt
    have hhub : r.slHubTree d = ((r.slTy d).norm (r.slParts d).nx.2.1).1 := by
      unfold Record.slHubTree; rw [hs]; rfl
    rw [hhub]
    refine nodup_append_of_disj_sl hO nB fun κ hκ hκO => ?_
    obtain ⟨hb, nX, nY, nL, nR⟩ := hOd κ hκO
    rcases cB κ hκ with h' | h'
    · rw [hty] at h'
      rcases hYm κ h' with h'' | h'' | h'' | h''
      · exact nY h''
      · omega
      · omega
      · exact nR h''
    · omega
  · -- the leaf is `y`; the hub is `x`
    have hcx : r.graph.slClosedX d = false := by unfold DartCode.slClosedX; rw [hs, hfin]; rfl
    have hvt' : r'.vertexTrees = ((r.vertexTrees.set (r.sbParts d).ix ((r.sbParts d).vx.1.1, r.slHubTree d)).eraseIdx
        (r.sbParts d).iy).map fun v => (rankBelow (ubKeep r.graph d) v.1, v.2) := by
      rw [hvt]; simp [hs]
    refine (Record.sl_new_keys_perm hS (Or.inl ⟨rfl, rfl⟩) _ _ hvt' hst).nodup_iff.mpr ?_
    obtain ⟨hXn, hXm⟩ := Record.sl_pre_x_keys hI hS (hcnt.1 hcx)
    have htx : r.slTx d = RTree.sbSubstCorner (r.graph.sbCname (r.graph.sbP d)) (r.sbParts d).xg
        (r.sbParts d).vx.1.2 := by unfold Record.slTx; rw [hcx]; rfl
    have hXlt : ∀ κ ∈ (r.slTx d).keys, κ < F₀ := by
      intro κ hκ
      rw [htx] at hκ
      rcases hXm κ hκ with h' | h' | h' | h'
      · have := hlt' κ (Or.inl h'); omega
      · have := hlt' _ (Or.inl h'.2); omega
      · omega
      · have := hlt' κ (Or.inr (Or.inr (Or.inl h'))); omega
    obtain ⟨nA, cA, -⟩ := RTree.norm_keys _ ((r.sbParts d).sLL.2, F₀) (htx ▸ hXn) hXlt
    have hhub : r.slHubTree d = ((r.slTx d).norm ((r.sbParts d).sLL.2, F₀)).1 := by
      unfold Record.slHubTree; rw [hs]; rfl
    rw [hhub]
    refine nodup_append_of_disj_sl hO nA fun κ hκ hκO => ?_
    obtain ⟨hb, nX, nY, nL, nR⟩ := hOd κ hκO
    rcases cA κ hκ with h' | h'
    · rw [htx] at h'
      rcases hXm κ h' with h'' | h'' | h'' | h''
      · exact nX h''
      · omega
      · omega
      · exact nL h''
    · have : F₀ ≤ κ := h'.1; omega

end Nodup

end SymPlGH.Paper.Section14Record
