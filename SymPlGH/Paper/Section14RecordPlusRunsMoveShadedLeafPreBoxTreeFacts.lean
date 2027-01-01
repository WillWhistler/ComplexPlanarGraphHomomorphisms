module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedTreeStep
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxKeys
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxExports
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow

/-!
# The runs of the shaded doubled leaf: the trees of the record before the box (Lemma
14.39(d))

The record before the box (`Record.slPreBox`) has distinct keys over its trees (`Record.slPreBox_keys_nodup`): the
keys of the two re-rooted trees are the old keys of the trees of `x` and `y`, some moved by the key bound `b`, the new
crossings have the key `2b` and the keys `2b + 1 + i`, and every other tree is old. The re-rooted tree of the leaf
sits at its place among the vertex trees (`Record.slPreBox_idx`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

/-! ## Assembling distinct keys -/

/-- **Distinct keys after a re-rooting with new crossings**: old keys `O`, `KX`, `KY`, `Lf`, `Rg` distinct and below
`b`; the re-rooted trees of `KX` and `KY` with keys `A` and `B`, some moved by `b`; new keys `C` from `2b` on. -/
theorem keys_assemble_preBox {b : ℕ} {O KX KY Lf Rg A B C : List ℕ} (hnd : (O ++ KX ++ KY ++ Lf ++ Rg).Nodup)
    (hlt : ∀ κ ∈ O ++ KX ++ KY ++ Lf ++ Rg, κ < b) (hA : A.Nodup) (hB : B.Nodup) (hC : C.Nodup)
    (cA : ∀ κ ∈ A, κ ∈ KX ∨ (b ≤ κ ∧ κ - b ∈ KX)) (cB : ∀ κ ∈ B, κ ∈ KY ∨ (b ≤ κ ∧ κ - b ∈ KY))
    (cC : ∀ κ ∈ C, 2 * b ≤ κ) : (O ++ A ++ B ++ C ++ Lf ++ Rg).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro κ
  have h1 := List.nodup_iff_count_le_one.mp hnd κ
  have h2 := List.nodup_iff_count_le_one.mp hnd (κ - b)
  have hA1 := List.nodup_iff_count_le_one.mp hA κ
  have hB1 := List.nodup_iff_count_le_one.mp hB κ
  have hC1 := List.nodup_iff_count_le_one.mp hC κ
  have l1 : 0 < (O ++ KX ++ KY ++ Lf ++ Rg).count κ → κ < b := fun h => hlt κ (List.count_pos_iff.mp h)
  have l2 : 0 < (O ++ KX ++ KY ++ Lf ++ Rg).count (κ - b) → κ - b < b :=
    fun h => hlt _ (List.count_pos_iff.mp h)
  have cA' : 0 < A.count κ → 0 < KX.count κ ∨ (b ≤ κ ∧ 0 < KX.count (κ - b)) := by
    intro h
    rcases cA κ (List.count_pos_iff.mp h) with h | h
    · exact Or.inl (List.count_pos_iff.mpr h)
    · exact Or.inr ⟨h.1, List.count_pos_iff.mpr h.2⟩
  have cB' : 0 < B.count κ → 0 < KY.count κ ∨ (b ≤ κ ∧ 0 < KY.count (κ - b)) := by
    intro h
    rcases cB κ (List.count_pos_iff.mp h) with h | h
    · exact Or.inl (List.count_pos_iff.mpr h)
    · exact Or.inr ⟨h.1, List.count_pos_iff.mpr h.2⟩
  have cC' : 0 < C.count κ → 2 * b ≤ κ := fun h => cC κ (List.count_pos_iff.mp h)
  simp only [List.count_append] at h1 h2 l1 l2 ⊢
  omega

/-- The keys of the new crossings of the trees of the left side are taken in order from the list of keys. -/
theorem sbStretchCross_keys_sublist : ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)),
    keys.length = nodes.length → ((sbStretchCross fs keys nodes).flatMap fun v => v.2.keys).Sublist keys
  | [], _, _, _ => by simp [sbStretchCross]
  | f :: fs, keys, nodes, hl => by
    by_cases h : f.1 = true
    · have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys nodes := by simp [sbStretchCross, h]
      rw [e']; exact sbStretchCross_keys_sublist fs keys nodes hl
    · have hf : f.1 = false := by simpa using h
      have hl' : keys.tail.length = nodes.tail.length := by simp [hl]
      cases hn : nodes.headD none with
      | none =>
        have e' : sbStretchCross (f :: fs) keys nodes = sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e']
        exact (sbStretchCross_keys_sublist fs keys.tail nodes.tail hl').trans (List.tail_sublist keys)
      | some p =>
        have e' : sbStretchCross (f :: fs) keys nodes =
            (0, .crossing (keys.headD 0) p true (.equality .nil)) :: sbStretchCross fs keys.tail nodes.tail := by
          rw [List.headD_eq_head?_getD] at hn; simp [sbStretchCross, hf, hn]
        rw [e']
        cases keys with
        | nil =>
          cases nodes with
          | nil => simp at hn
          | cons a l => simp at hl
        | cons k ks =>
          simp only [List.flatMap_cons, RTree.keys, RForest.keys, List.headD_cons, List.tail_cons,
            List.cons_append, List.nil_append]
          exact (sbStretchCross_keys_sublist fs ks nodes.tail (by simpa using hl')).cons₂ k

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) {r : Record} (R : Record) {d : ℕ}

/-- **The keys of the new crossings**: distinct and from `2b` on. -/
theorem sbNewCross_keys : ((r.sbNewCross d).flatMap fun v => v.2.keys).Nodup ∧
    ∀ κ ∈ (r.sbNewCross d).flatMap (fun v => v.2.keys), 2 * r.sbKeyBound ≤ κ := by
  have hL : (r.sbLeftKeys d).length = (r.sbParts d).sL.1.length := by simp [Record.sbLeftKeys]
  have hsub := sbStretchCross_keys_sublist (r.sbJI d) (r.sbLeftKeys d) (r.sbParts d).sL.1 hL
  have hLn : (r.sbLeftKeys d).Nodup := by
    unfold Record.sbLeftKeys
    exact List.Nodup.map (fun a b e => by simpa using e) List.nodup_range
  have hLk : ∀ κ ∈ r.sbLeftKeys d, 2 * r.sbKeyBound + 1 ≤ κ := by
    intro κ hκ; unfold Record.sbLeftKeys at hκ
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hκ; omega
  rw [sbNewCross_eq, List.flatMap_append]
  cases hs : (r.sbParts d).sI.1 with
  | none =>
    simp only [crossTreeOf, List.flatMap_nil, List.nil_append]
    exact ⟨hsub.nodup hLn, fun κ hκ => by have := hLk κ (hsub.subset hκ); omega⟩
  | some p =>
    simp only [crossTreeOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, RTree.keys, RForest.keys,
      List.cons_append, List.nil_append]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => by have := hLk _ (hsub.subset hm); omega, hsub.nodup hLn⟩, ?_⟩
    intro κ hκ
    rcases List.mem_cons.mp hκ with rfl | hκ
    · exact le_rfl
    · have := hLk κ (hsub.subset hκ); omega

variable (hI : RunInv K r) (h : SLShape r d)
include hI h

omit hI in
/-- The keys of the re-rooted vertex trees, by parts. -/
theorem sbRrTrees_keys_perm : ((r.sbRrTrees d).flatMap fun v => v.2.keys).Perm
    (sbOtherVKeys r d ++ ((r.sbParts d).vx.1.2.keys ++ (r.sbParts d).vy.1.2.keys)) := by
  have hl : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]
  have hv := flatMap_perm_two (r.sbRrTrees d) (fun v => v.2.keys) (0, .equality .nil)
    (hl ▸ h.ix_lt) (hl ▸ h.iy_lt) h.ix_ne
  have ho : (((List.range (r.sbRrTrees d).length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧
      k ≠ (r.sbParts d).iy)).map fun k => (r.sbRrTrees d).getD k (0, .equality .nil)) = sbOthersV r d := by
    rw [hl]
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact slRrTrees_getD_other h hk.2.1 hk.2.2
  rw [ho, slRrTrees_getD_x h, slRrTrees_getD_y h] at hv
  exact hv

omit hI in
/-- The keys of the hanging trees of the stretches, by parts. -/
theorem stretches_keys_perm_sl : (r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys).Perm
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

/-- **The keys over the trees of the record before the box are distinct.** -/
theorem slPreBox_keys_nodup : ((r.slPreBox ops R d).trees.flatMap RTree.keys).Nodup := by
  obtain ⟨hnd, hlt⟩ := sl_box_key_parts hI h
  obtain ⟨hxn, hxm⟩ := sl_vx_keys hI h
  obtain ⟨hyn, hym⟩ := sl_vy_keys hI h
  obtain ⟨hcn, hcm⟩ := sbNewCross_keys (r := r) (d := d)
  have e : (r.slPreBox ops R d).trees.flatMap RTree.keys = (r.sbRrTrees d).flatMap (fun v => v.2.keys) ++
      (r.sbNewCross d).flatMap (fun v => v.2.keys) ++
      r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys := by
    have := rtrees_keys (r.slPreBox ops R d)
    rw [slPreBox_vertexTrees, slPreBox_stretches, List.flatMap_append] at this
    exact this
  have hp := sbRrTrees_keys_perm (r := r) (d := d) h
  have hs := stretches_keys_perm_sl (r := r) (d := d) h
  rw [e]
  have hA := keys_assemble_preBox (O := sbOtherVKeys r d ++ sbOtherSKeys r d) (KX := (r.sbX d).keys)
    (KY := (r.sbY d).keys) (Lf := leftKeys ((r.sbParts d).J ++ (r.sbParts d).I))
    (Rg := rightKeys ((r.sbParts d).J ++ (r.sbParts d).I)) (b := r.sbKeyBound) hnd hlt hxn hyn hcn hxm hym hcm
  refine (List.Perm.nodup_iff ?_).mpr hA
  refine ((hp.append_right _).append hs).trans (List.perm_iff_count.mpr fun x => ?_)
  simp only [List.count_append]
  omega

omit hI in
/-- **The re-rooted tree of the leaf at its place among the vertex trees.** -/
theorem slPreBox_idx : (r.sbRrTrees d)[r.slTuIdx d]? =
    some (r.slTuRoot d, (if r.graph.slSide d then (r.sbParts d).vy else (r.sbParts d).vx).1.2) := by
  have hl : (r.sbRrTrees d).length = r.vertexTrees.length := by simp [Record.sbRrTrees]
  unfold slTuIdx slTuRoot
  cases r.graph.slSide d
  · have := slRrTrees_getD_x h
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact h.ix_lt)] at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [hl]; exact h.ix_lt), this]
  · have := slRrTrees_getD_y h
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact h.iy_lt)] at this
    simp only [↓reduceIte]
    rw [List.getElem?_eq_getElem (by rw [hl]; exact h.iy_lt), this]

end Record

end SymPlGH.Paper.Section14Record
