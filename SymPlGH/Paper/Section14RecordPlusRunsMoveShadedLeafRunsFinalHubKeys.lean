module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsFinalHubRow
public import SymPlGH.Paper.Section14RecordMoveShadedLeafInvKeys

/-!
# The final digon: the keys of the trees around the box of the hub (proof of Lemma 14.23)

In the final digon with the leaf on the shore `R` (`slSide d = true`), the closed tree `th₀` of the hub is the
re-rooted tree of `x` closed by its graft (`Record.slTh₀_eq_side`). Its keys are keys of the old tree of `x`, keys moved by
the bound `b`, the key `2b` and the keys of the trees of the left side, and they are distinct (`Record.slTh₀_keys`).
The trees after the first retirement with the closed tree of the hub as one tree (`Record.slHubRec`) have the keys of
the other vertex trees, of the surviving hanging trees and of `th₀` (`Record.slHubRec_keys_perm`), so they are distinct
(`Record.slHubRec_keysNodup`), and so are those of the trees after the first retirement (`Record.slFin₁_keysNodup`).
At the records of the run all three hold (`sl_hub_keys_facts`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

theorem slTh₀_eq_side (r : Record) (d : ℕ) (hside : r.graph.slSide d = true) :
    r.slTh₀ d = closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg := by
  unfold slTh₀; rw [hside]; rfl

section Keys

variable {r : Record} {d : ℕ} (hI : RunInv K r) (hS : SLShape r d) (hside : r.graph.slSide d = true)
include hI hS hside

/-- **The keys of the closed tree of the hub**: distinct, and each a key of the old tree of `x`, one moved by `b`, the
key `2b` or a key of a tree of the left side. -/
theorem slTh₀_keys :
    (r.slTh₀ d).keys.Nodup ∧ ∀ κ ∈ (r.slTh₀ d).keys,
      κ ∈ (r.sbX d).keys ∨ (r.sbKeyBound ≤ κ ∧ κ - r.sbKeyBound ∈ (r.sbX d).keys) ∨ κ = 2 * r.sbKeyBound ∨
        κ ∈ leftKeys ((r.sbParts d).J ++ (r.sbParts d).I) := by
  rw [slTh₀_eq_side r d hside]
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI hS
  set b := r.sbKeyBound
  obtain ⟨l₁, l₂, h₁, h₂⟩ := sb_rerootAt_keys r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) hS.rootX
  have hvx : (r.sbParts d).vx = sbRerootAt r.graph b (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil))
    (r.graph.sbLinv (r.graph.sbLinv (r.graph.sbP d))) := rfl
  rw [← hvx] at h₂
  have hX : (r.sbX d).keys = (r.vertexTrees.getD (r.sbParts d).ix (0, .equality .nil)).2.keys := rfl
  rw [← hX] at h₁
  have hxg := xgR_keys_subperm (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I)
  have hxg' : (r.sbParts d).xg = xgR (2 * b) (r.sbParts d).sI.1 ((r.sbParts d).J ++ (r.sbParts d).I) := rfl
  rw [← hxg'] at hxg
  have hcount : ∀ x, (closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg).keys.count x =
      (r.sbParts d).vx.1.2.keys.count x + 1 * (r.sbParts d).xg.keys.count x := by
    intro x; rw [keys_closedWith, List.count_append]; omega
  have mem : ∀ κ, κ ∈ (closedWith (r.sbParts d).vx.1.2 (r.sbParts d).xg).keys ↔
      κ ∈ (r.sbParts d).vx.1.2.keys ∨ κ ∈ (r.sbParts d).xg.keys := by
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

variable (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (R : Record) (N : ℕ)

omit hI in
/-- **The keys of the trees after the first retirement with the closed tree of the hub as one tree**: those of the
other vertex trees, of the surviving hanging trees and of the closed tree of the hub. -/
theorem slHubRec_keys_perm (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) :
    ((r.slHubRec ops scale R d N).trees.flatMap RTree.keys).Perm
      (r.sbOtherVKeys d ++ r.sbOtherSKeys d ++ (r.slTh₀ d).keys) := by
  set E : ℕ → Prop := fun k => k = r.graph.sbE₁ d ∨ k = r.graph.sbE₂ d with hEdef
  set G : ℕ × List (Bool × RTree) → ℕ × List (Bool × RTree) := fun s =>
    if s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d then (s.1, s.2.filter fun _ => false) else s with hG
  set V := r.vertexTrees with hV
  set V₁ := ((r.sbRrTrees d).set (r.sbParts d).iy ((r.sbParts d).vy.1.1, .equality .nil)).set (r.sbParts d).ix
    ((r.sbParts d).vx.1.1, r.slTh₀ d) with hV₁
  have hstr : (r.slHubRec ops scale R d N).stretches = r.stretches.map G := by
    show (r.slBoxStretches d).map _ = _
    unfold slBoxStretches
    rw [List.map_map]
    refine List.map_congr_left fun s _ => ?_
    by_cases h : s.1 = r.graph.sbE₁ d ∨ s.1 = r.graph.sbE₂ d
    · simp [hG, h]
    · simp [hG, h]
  have htr : (r.slHubRec ops scale R d N).trees = V₁.map Prod.snd ++
      ((r.stretches.map G).flatMap fun s => s.2.map Prod.snd) := by
    show V₁.map Prod.snd ++ ((r.slHubRec ops scale R d N).stretches.flatMap fun s => s.2.map Prod.snd) = _
    rw [hstr]
  have hl : V₁.length = V.length := by simp [hV₁, sbRrTrees, hV]
  have hix := hS.ix_lt
  have hiy := hS.iy_lt
  have hne := hS.ix_ne
  have hgx : V₁.getD (r.sbParts d).ix (0, .equality .nil) = ((r.sbParts d).vx.1.1, r.slTh₀ d) := by
    rw [hV₁, List.getD_eq_getElem _ _ (by simp [sbRrTrees]; omega), List.getElem_set_self]
  have hgy : V₁.getD (r.sbParts d).iy (0, .equality .nil) = ((r.sbParts d).vy.1.1, .equality .nil) := by
    rw [hV₁, list_getD_set_ne _ _ _ hne, List.getD_eq_getElem _ _ (by simp [sbRrTrees]; omega),
      List.getElem_set_self]
  have hgo : ∀ k, k ≠ (r.sbParts d).ix → k ≠ (r.sbParts d).iy →
      V₁.getD k (0, .equality .nil) = V.getD k (0, .equality .nil) := by
    intro k h₁ h₂
    rw [hV₁, list_getD_set_ne _ _ _ (Ne.symm h₁), list_getD_set_ne _ _ _ (Ne.symm h₂)]
    unfold sbRrTrees
    rw [list_getD_set_ne _ _ _ (Ne.symm h₂), list_getD_set_ne _ _ _ (Ne.symm h₁)]
  have hv := flatMap_perm_two V₁ (fun v => v.2.keys) (0, .equality .nil) (hl ▸ hix) (hl ▸ hiy) hne
  have ho : (((List.range V₁.length).filter fun k => decide (k ≠ (r.sbParts d).ix ∧ k ≠ (r.sbParts d).iy)).map
      fun k => V₁.getD k (0, .equality .nil)).flatMap (fun v => v.2.keys) = r.sbOtherVKeys d := by
    rw [hl, sbOtherVKeys]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    exact hgo k hk.2.1 hk.2.2
  rw [ho, hgx, hgy] at hv
  -- the hanging trees
  have hst := TreeAdd.strs treeAdd_keys (fun _ => false) (r.graph.sbE₁ d) (r.graph.sbE₂ d) r.stretches
  have hrem := stretches_removed (fun _ => false) hE r.stretches hdarts
  have hI' : (r.stretches.lookup (r.graph.sbE₁ d)).getD [] = (r.sbParts d).I := rfl
  have hJ' : (r.stretches.lookup (r.graph.sbE₂ d)).getD [] = (r.sbParts d).J := rfl
  rw [hI', hJ'] at hrem
  simp only [Bool.not_false, List.filter_true] at hrem hst
  have hold : (r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys).Perm
      (r.sbOtherSKeys d ++ ((r.sbParts d).J ++ (r.sbParts d).I).flatMap fun f => f.2.keys) := by
    have h₁ := ((List.filter_append_perm (fun s : ℕ × List (Bool × RTree) => ubKeep r.graph d s.1)
      r.stretches).flatMap_right fun s => s.2.flatMap fun f => f.2.keys).symm
    rw [List.flatMap_append] at h₁
    refine h₁.trans (List.Perm.append_left _ ?_)
    have e : ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap fun s => s.2.flatMap fun f => f.2.keys) =
        ((r.stretches.filter fun s => !ubKeep r.graph d s.1).flatMap Prod.snd).flatMap fun f => f.2.keys := by
      rw [List.flatMap_assoc]
    rw [e]
    exact hS.removed.flatMap_right _
  have e1 : (V₁.map Prod.snd).flatMap RTree.keys = V₁.flatMap fun v => v.2.keys := by simp [List.flatMap_map]
  have e2 : (r.stretches.flatMap fun s => s.2.map Prod.snd).flatMap RTree.keys =
      r.stretches.flatMap fun s => s.2.flatMap fun f => f.2.keys := by
    simp [List.flatMap_assoc, List.flatMap_map]
  have e3 : (((r.sbParts d).J ++ (r.sbParts d).I).map Prod.snd).flatMap RTree.keys =
      ((r.sbParts d).J ++ (r.sbParts d).I).flatMap fun f => f.2.keys := by simp [List.flatMap_map]
  have hrem' := hrem.flatMap_right RTree.keys
  rw [e3] at hrem'
  rw [e2] at hst
  rw [htr, List.flatMap_append, e1]
  refine List.perm_iff_count.mpr fun x => ?_
  have c1 := hv.count_eq x
  have c2 := hst.count_eq x
  have c3 := hrem'.count_eq x
  have c4 := hold.count_eq x
  simp only [List.count_append, RTree.keys, RForest.keys, List.count_nil] at c1 c2 c3 c4 ⊢
  rw [hG]
  omega

/-- **The keys of the trees after the first retirement with the closed tree of the hub as one tree are distinct.** -/
theorem slHubRec_keysNodup (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) :
    ((r.slHubRec ops scale R d N).trees.flatMap RTree.keys).Nodup := by
  refine (slHubRec_keys_perm hS hside ops scale R N hdarts hE).nodup_iff.mpr ?_
  obtain ⟨hnd, hlt⟩ := sl_old_parts hI hS
  obtain ⟨hTn, hTm⟩ := slTh₀_keys hI hS hside
  have hO : (r.sbOtherVKeys d ++ r.sbOtherSKeys d).Nodup :=
    hnd.sublist (by simp only [List.append_assoc]; exact (List.sublist_append_left _ _).append_left _)
  refine nodup_append_of_disj_sl hO hTn fun κ hκ hκO => ?_
  have hc := List.nodup_iff_count_le_one.mp hnd κ
  have hp := List.count_pos_iff.mpr hκO
  have hb : κ < r.sbKeyBound := hlt κ (by simp only [List.mem_append] at hκO ⊢; tauto)
  simp only [List.count_append] at hc hp
  rcases hTm κ hκ with h' | h' | h' | h'
  · have := List.count_pos_iff.mpr h'; omega
  · omega
  · omega
  · have := List.count_pos_iff.mpr h'; omega

/-- **The keys of the trees after the first retirement are distinct.** -/
theorem slFin₁_keysNodup (hdarts : (r.stretches.map Prod.fst).Nodup) (hE : r.graph.sbE₁ d ≠ r.graph.sbE₂ d) :
    ((r.slFin₁ ops scale R d N).trees.flatMap RTree.keys).Nodup :=
  (slHubRec_perm ops scale r R d N treeAdd_keys hside hS.ix_lt hS.ix_ne hdarts hE).nodup_iff.mp
    (slHubRec_keysNodup hI hS hside ops scale R N hdarts hE)

end Keys

end Record

section Run

variable {n : ℕ} {Pr : Presentation n n} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp}
  {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- **At the records of the run in the final digon, the keys around the box of the hub are distinct.** -/
theorem sl_hub_keys_facts (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (x : Input D) (r r' : Record)
    (d N : ℕ) (hH : Holds D K Kt letters decs PM x r) (ha : Applies r .shadedLeaf d)
    (hside : r.graph.slSide d = true) :
    (r.slTh₀ d).keys.Nodup ∧ ((r.slHubRec ops scale r' d N).trees.flatMap RTree.keys).Nodup ∧
      ((r.slFin₁ ops scale r' d N).trees.flatMap RTree.keys).Nodup := by
  have hI := hH.1
  have hH₀ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, nm, Dt, _, _, st, hden, hu, -, -, -, -⟩ := hH₀
  obtain ⟨e, hde⟩ := hden.exists_e
  have hS := slShape_of_denotes hde hu hI ha
  have hE := sl_sbE_ne hde hu ha
  exact ⟨(Record.slTh₀_keys hI hS hside).1,
    Record.slHubRec_keysNodup hI hS hside ops scale r' N hI.stretchesKeyed.1 hE,
    Record.slFin₁_keysNodup hI hS hside ops scale r' N hI.stretchesKeyed.1 hE⟩

end Run

end SymPlGH.Paper.Section14Record
