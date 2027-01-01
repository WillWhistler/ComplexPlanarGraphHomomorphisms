module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab
public import SymPlGH.Paper.Section14RecordPlusRunsMoveTreeData
public import SymPlGH.Paper.Section14RecordMoveShadedLeafBoxCups
public import SymPlGH.Paper.Section14RecordMoveShadedMergedWords
public import SymPlGH.Paper.Section14RecordMoveShadedPipeHyps

/-!
# Facts for the cup of the string of `I` (Lemma 14.40)

The items of a tree are its crossings, with their nodes, and its readout leaves (`RTree.ritems_kn`); the keys of
the trees being distinct, a key has one node (`trees_keyNode_unique`). The items of a stretch go with the entries of
its contour, one by one (`stretchZ_fst`, `stretchZ_snd`). A written string writes no letters (`pushAll_noLetterS`).
The items past which the first content is rotated are those of the entries after `Q_y` and then the items of `I`
(`Record.sbRot₁_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The items of a tree are its crossings and its readout leaves**, with their nodes. -/
theorem RTree.ritems_kn : ∀ (t : RTree), ∀ it ∈ t.ritems,
    (∀ b, it.side = some b → (it.key, it.node) ∈ t.crossingsKN) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ t.readoutsKND)
  | .equality cs, it, h => by
    simpa [RTree.ritems, RTree.crossingsKN, RTree.readoutsKND] using RForest.ritems_kn cs it h
  | .crossing key p inv c, it, h => by
    simp only [RTree.ritems, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · exact ⟨fun _ _ => by simp [RTree.crossingsKN], fun h => by simp at h⟩
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_kn c it h
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · simp only [RTree.crossingsKN, List.mem_cons]; exact .inr (h₁ b hb)
      · obtain ⟨e, he⟩ := h₂ hb; exact ⟨e, by simpa [RTree.readoutsKND] using he⟩
    · exact ⟨fun _ _ => by simp [RTree.crossingsKN], fun h => by simp at h⟩
    · simp at h
  | .readout key w p n, it, h => by
    simp only [RTree.ritems, List.mem_singleton] at h
    subst h
    exact ⟨fun b hb => by simp at hb, fun _ => ⟨n, by simp [RTree.readoutsKND]⟩⟩
  | .corner _, it, h => by simp [RTree.ritems] at h

/-- The items of a forest are its crossings and its readout leaves. -/
theorem RForest.ritems_kn : ∀ (cs : RForest), ∀ it ∈ cs.ritems,
    (∀ b, it.side = some b → (it.key, it.node) ∈ cs.crossingsKN) ∧
      (it.side = none → ∃ e, (it.key, it.node, e) ∈ cs.readoutsKND)
  | .nil, it, h => by simp [RForest.ritems] at h
  | .cons t rest, it, h => by
    simp only [RForest.ritems, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨h₁, h₂⟩ := RTree.ritems_kn t it h
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · simp only [RForest.crossingsKN, List.mem_append]; exact .inl (h₁ b hb)
      · obtain ⟨e, he⟩ := h₂ hb; exact ⟨e, by simp only [RForest.readoutsKND, List.mem_append]; exact .inl he⟩
    · obtain ⟨h₁, h₂⟩ := RForest.ritems_kn rest it h
      refine ⟨fun b hb => ?_, fun hb => ?_⟩
      · simp only [RForest.crossingsKN, List.mem_append]; exact .inr (h₁ b hb)
      · obtain ⟨e, he⟩ := h₂ hb; exact ⟨e, by simp only [RForest.readoutsKND, List.mem_append]; exact .inr he⟩
end

/-- The keys of the crossings and of the readout leaves of a tree, with their nodes. -/
def RTree.keyNodes (t : RTree) : List (ℕ × ℕ) := t.crossingsKN ++ t.readoutsKND.map fun x => (x.1, x.2.1)

theorem RTree.keyNodes_perm (t : RTree) : (t.keyNodes.map Prod.fst).Perm t.keys := by
  refine List.Perm.trans ?_ (RTree.keys_perm t).symm
  unfold RTree.keyNodes
  rw [List.map_append, RTree.crossingsKN_eq, List.map_map, List.map_map]
  rfl

theorem keyNodes_flat_perm : ∀ ts : List RTree,
    ((ts.flatMap RTree.keyNodes).map Prod.fst).Perm (ts.flatMap RTree.keys)
  | [] => List.Perm.refl _
  | t :: ts => by
    simp only [List.flatMap_cons, List.map_append]
    exact (RTree.keyNodes_perm t).append (keyNodes_flat_perm ts)

/-- **A key of the trees has one node**, the keys of the trees being distinct. -/
theorem trees_keyNode_unique {ts : List RTree} (hnd : (ts.flatMap RTree.keys).Nodup) {κ p p' : ℕ}
    (h : (κ, p) ∈ ts.flatMap RTree.crossingsKN ∨ ∃ e, (κ, p, e) ∈ ts.flatMap RTree.readoutsKND)
    (h' : (κ, p') ∈ ts.flatMap RTree.crossingsKN ∨ ∃ e, (κ, p', e) ∈ ts.flatMap RTree.readoutsKND) : p = p' := by
  have hperm := keyNodes_flat_perm ts
  have hnd' := hperm.nodup_iff.mpr hnd
  have mem : ∀ {q}, ((κ, q) ∈ ts.flatMap RTree.crossingsKN ∨ ∃ e, (κ, q, e) ∈ ts.flatMap RTree.readoutsKND) →
      (κ, q) ∈ ts.flatMap RTree.keyNodes := by
    intro q hq
    rcases hq with hq | ⟨e, hq⟩
    · obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp hq
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append_left _ hq⟩
    · obtain ⟨t, ht, hq⟩ := List.mem_flatMap.mp hq
      exact List.mem_flatMap.mpr ⟨t, ht, List.mem_append_right _ (List.mem_map.mpr ⟨_, hq, rfl⟩)⟩
  have e := List.inj_on_of_nodup_map hnd' (mem h) (mem h') rfl
  exact (Prod.mk.inj e).2

/-- **The items of a stretch with the entries of its contour.** -/
def stretchZ (fs : List (Bool × RTree)) : List (RItem × (ℕ × Bool)) := fs.flatMap fun f => f.2.zitems

theorem stretchZ_fst (fs : List (Bool × RTree)) : (stretchZ fs).map Prod.fst = stretchItemsOf fs := by
  simp [stretchZ, stretchItemsOf, List.map_flatMap, RTree.zitems_fst]

theorem stretchZ_snd (fs : List (Bool × RTree)) : (stretchZ fs).map Prod.snd = stretchContour fs := by
  simp [stretchZ, stretchContour, List.map_flatMap, RTree.zitems_snd]

theorem length_stretchItemsOf (fs : List (Bool × RTree)) :
    (stretchItemsOf fs).length = (stretchContour fs).length := by
  rw [← stretchZ_fst, ← stretchZ_snd, List.length_map, List.length_map]

/-- **A written string writes no letters.** -/
theorem pushAll_noLetterS (ws : WordProgram) : ∀ (l : List (ℕ × Bool)) (q : ℕ), ws.length ≤ q →
    q < (pushAll ws l).2.length → ∀ c o, (pushAll ws l).2.getD q .empty ≠ .letter c o
  | [], q, h₁, h₂ => by simp [pushAll] at h₂; omega
  | x :: xs, q, h₁, h₂ => by
    intro c o
    have ih := pushAll_noLetterS ws xs q h₁
    simp only [pushAll] at h₂ ⊢
    generalize (pushAll ws xs) = A at ih h₂ ⊢
    obtain ⟨acc, w⟩ := A
    obtain ⟨p, b⟩ := x
    simp only at ih h₂ ⊢
    cases acc <;> cases b <;> simp only [pushNodeS] at h₂ ⊢
    · exact ih h₂ c o
    · by_cases hq : q < w.length
      · rw [List.getD_append _ _ _ _ hq]; exact ih hq c o
      · have e : q = w.length := by simp at h₂; omega
        subst e; simp
    · by_cases hq : q < w.length
      · rw [List.getD_append _ _ _ _ hq]; exact ih hq c o
      · have e : q = w.length := by simp at h₂; omega
        subst e; simp
    · by_cases hq : q < w.length
      · rw [List.getD_append _ _ _ _ hq]; exact ih hq c o
      · simp at h₂
        rcases Nat.lt_or_ge q (w.length + 1) with h | h
        · have e : q = w.length := by omega
          subst e; simp
        · have e : q = w.length + 1 := by omega
          subst e; simp [List.getD_eq_getElem?_getD]

namespace Record

variable {K : RecordKit} {r : Record} {d : ℕ}

/-- **The items past which the first content is rotated**: those of the entries after `Q_y`, then the items of `I`. -/
theorem sbRot₁_split (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) :
    r.sbRot₁ d = r.sbRotO₁ d ++ stretchItemsOf (r.sbParts d).I := by
  have hp := SymPlGH.Paper.Section14Record.Record.sb_entry_starts hI (sbF₁_mem hFS) hFS.q_mem
  have e : r.graph.right.getD (r.graph.sbQ d) 0 = r.graph.sbE₁ d := hR₁
  rw [e] at hp
  have hp' : stretchItemsOf (r.sbParts d).I <+:
      (r.sbF₁ d).2.1.getD ((r.sbF₁ d).1.idxOf (r.graph.sbQ d)) [] := hp
  unfold Record.sbRot₁ Record.sbRotO₁
  rw [← List.prefix_iff_eq_take.mp hp']

/-- **The items past which the second content is rotated**: those of the entries after `P_x`, then the items of
`J`. -/
theorem sbRot₂_split (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    r.sbRot₂ d = r.sbRotO₂ d ++ stretchItemsOf (r.sbParts d).J := by
  have hp := SymPlGH.Paper.Section14Record.Record.sb_entry_starts hI (sbF₂_mem hFS) hFS.p_mem
  have e : r.graph.right.getD (r.graph.sbP d) 0 = r.graph.sbE₂ d := hR₂
  rw [e] at hp
  have hp' : stretchItemsOf (r.sbParts d).J <+:
      (r.sbF₂ d).2.1.getD ((r.sbF₂ d).1.idxOf (r.graph.sbP d)) [] := hp
  unfold Record.sbRot₂ Record.sbRotO₂
  rw [← List.prefix_iff_eq_take.mp hp']

/-- **The items of the stretches `J` and `I` are items of the record.** -/
theorem sbJI_items_mem (hI : RunInv K r) (hFS : SBFaceShape r d)
    (hR₁ : r.graph.R (r.graph.sbQ d) = r.graph.sbE₁ d) (hR₂ : r.graph.R (r.graph.sbP d) = r.graph.sbE₂ d) :
    ∀ it ∈ stretchItemsOf (r.sbJI d), it ∈ r.allItems := by
  intro it hit
  unfold stretchItemsOf at hit
  rw [List.flatMap_append] at hit
  rcases List.mem_append.mp hit with h | h
  · have hm : it ∈ r.sbRot₂ d := by rw [sbRot₂_split hI hFS hR₂]; exact List.mem_append_right _ h
    exact List.mem_flatMap.mpr ⟨_, sbF₂_mem hFS, rot_mem_flatten _ _ _ (.inl hm)⟩
  · have hm : it ∈ r.sbRot₁ d := by rw [sbRot₁_split hI hFS hR₁]; exact List.mem_append_right _ h
    exact List.mem_flatMap.mpr ⟨_, sbF₁_mem hFS, rot_mem_flatten _ _ _ (.inl hm)⟩

end Record

end SymPlGH.Paper.Section14Record
