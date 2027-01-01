module

public import SymPlGH.Paper.Section14RecordMoveM2InvReroot
public import SymPlGH.Paper.Section14RecordMoveM2InvWords
public import SymPlGH.Paper.Section14RecordMoveM2InvRunFaces
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped

/-!
# The program and the trees after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The merged tree is the normal form of the crossing by the string of the pieces above the re-rooted tree of the first
neighbour, beside that of the second (`m2Raw`). Its parts refer to the program written for the pieces, with keys
below the next fresh key and readout leaves that fit (`m2Raw_facts`), so the normal form refers backwards, refers to
its program and its readout leaves fit (`RTree.norm_spec`). The other trees are trees of the record. So after the
move the program refers backwards (`m2Core_backward`) and has nonempty strings (`m2Core_wordsNonempty`), the trees are in
normal form (`m2Core_treesNormal`), refer to the program (`m2Core_treesBelow`) and their readout leaves fit
(`m2Core_fit`), and the expressions refer to the program (`m2Core_exprsBelow`).

The facts used about the graph: the vertices of `ra` and of `R (L z)` have trees (`hx`, `hx'`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## Keys below the bound -/

mutual
/-- The keys of a re-rooted tree: keys of the tree, shifted keys of the tree, keys of the attached tree. -/
theorem RTree.keys_rerootIn_sub (b k : ℕ) : ∀ (t H : RTree), ∀ κ ∈ (t.rerootIn b k H).keys,
    κ ∈ t.keys ∨ (∃ κ' ∈ t.keys, κ = b + κ') ∨ κ ∈ H.keys
  | .equality cs, H, κ, h => by
    rcases RForest.keys_rerootIn_sub b k cs H [] κ h with h | h | h | h
    · exact Or.inl (by simpa [RTree.keys] using h)
    · simp at h
    · exact Or.inr (Or.inl (by simpa [RTree.keys] using h))
    · exact Or.inr (Or.inr h)
  | .crossing key p inv c, H, κ, h => by
    rcases RTree.keys_rerootIn_sub b k c _ κ h with h | ⟨κ', h₁, h₂⟩ | h
    · exact Or.inl (by simp [RTree.keys, h])
    · exact Or.inr (Or.inl ⟨κ', by simp [RTree.keys, h₁], h₂⟩)
    · simp only [RTree.keys, List.mem_cons] at h
      rcases h with h | h
      · exact Or.inr (Or.inl ⟨key, by simp [RTree.keys], h⟩)
      · exact Or.inr (Or.inr h)
  | .readout _ _ _ _, H, κ, h => Or.inr (Or.inr h)
  | .corner _, H, κ, h => Or.inr (Or.inr h)

/-- The keys of a re-rooted forest. -/
theorem RForest.keys_rerootIn_sub (b k : ℕ) : ∀ (cs : RForest) (H : RTree) (pre : List RTree),
    ∀ κ ∈ (RForest.rerootIn b k cs H pre).keys,
    κ ∈ cs.keys ∨ κ ∈ pre.flatMap RTree.keys ∨ (∃ κ' ∈ cs.keys ++ pre.flatMap RTree.keys, κ = b + κ') ∨ κ ∈ H.keys
  | .nil, H, pre, κ, h => Or.inr (Or.inr (Or.inr h))
  | .cons t rest, H, pre, κ, h => by
    simp only [RForest.rerootIn] at h
    split at h
    · rcases RTree.keys_rerootIn_sub b k t _ κ h with h | ⟨κ', h₁, h₂⟩ | h
      · exact Or.inl (by simp [RForest.keys, h])
      · exact Or.inr (Or.inr (Or.inl ⟨κ', by simp [RForest.keys, h₁], h₂⟩))
      · simp only [RTree.keys, RForest.keys_ofTrees, List.mem_flatMap, List.mem_append, List.mem_cons,
          List.mem_reverse] at h
        obtain ⟨u, hu, hκ⟩ := h
        rcases hu with hu | rfl | hu
        · exact Or.inl (by
            simp only [RForest.keys, List.mem_append]
            exact Or.inr ((RForest.mem_trees hu).2.1 κ hκ))
        · exact Or.inr (Or.inr (Or.inr hκ))
        · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨u, hu, hκ⟩))
    · rcases RForest.keys_rerootIn_sub b k rest H (t :: pre) κ h with h | h | ⟨κ', h₁, h₂⟩ | h
      · exact Or.inl (by simp [RForest.keys, h])
      · simp only [List.flatMap_cons, List.mem_append] at h
        rcases h with h | h
        · exact Or.inl (by simp [RForest.keys, h])
        · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr (Or.inl ⟨κ', ?_, h₂⟩))
        simp only [List.flatMap_cons, List.mem_append, RForest.keys] at h₁ ⊢
        tauto
      · exact Or.inr (Or.inr (Or.inr h))
end

theorem lt_keyBound_of_mem (r : Record) {κ : ℕ} (h : κ ∈ r.usedKeys) : κ < r.keyBound := by
  unfold Record.keyBound
  have : ∀ l : List ℕ, κ ∈ l → κ ≤ l.foldr max 0 := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons a l ih =>
      simp only [List.mem_cons] at hl
      simp only [List.foldr_cons]
      rcases hl with rfl | hl
      · exact le_max_left _ _
      · exact le_trans (ih hl) (le_max_right _ _)
  have := this _ h
  omega

theorem trees_eq_rtrees (r : Record) : r.trees = r.rtrees := rfl

theorem lt_keyBound_of_tree (r : Record) {t : RTree} (ht : t ∈ r.trees) {κ : ℕ} (hκ : κ ∈ t.keys) :
    κ < r.keyBound := by
  refine lt_keyBound_of_mem r ?_
  simp only [Record.usedKeys, List.mem_append, List.mem_flatMap]
  exact Or.inl ⟨t, ht, hκ⟩

/-- The tree at a dart is a tree of the record when its vertex has one. -/
theorem treeAt_mem {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) :
    r.treeAt j ∈ r.vertexTrees := by
  obtain ⟨v, hv, ha⟩ := hj
  have hs : (r.vertexTrees.find? fun v => r.atVertex v.1 j).isSome := by
    rw [List.find?_isSome]; exact ⟨v, hv, ha⟩
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  simp only [Record.treeAt, hw, Option.getD_some]
  exact List.mem_of_find?_eq_some hw

theorem treeAt_trees {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) : (r.treeAt j).2 ∈ r.trees := by
  simp only [Record.trees, List.mem_append, List.mem_map]
  exact Or.inl ⟨_, treeAt_mem hj, rfl⟩

/-- **The re-rooted tree at a dart** has its keys below twice the bound. -/
theorem rerootAt_keys {j : ℕ} (hj : ∃ v ∈ r.vertexTrees, r.atVertex v.1 j = true) :
    ∀ κ ∈ (r.rerootAt r.keyBound j).keys, κ < 2 * r.keyBound := by
  have ht := treeAt_trees hj
  intro κ hκ
  unfold Record.rerootAt at hκ
  split at hκ
  · have := lt_keyBound_of_tree r ht hκ; omega
  · rcases RTree.keys_rerootIn_sub _ _ _ _ κ hκ with h | ⟨κ', h₁, rfl⟩ | h
    · have := lt_keyBound_of_tree r ht h; omega
    · have := lt_keyBound_of_tree r ht h₁; omega
    · simp [RTree.keys] at h

/-! ## The normal form of the merged tree -/

variable (hI : RunInvCore K r) (h : m2Core r d = some r')
  (hx : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.m2Ra d) = true)
  (hx' : ∃ v ∈ r.vertexTrees, r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))) = true)

include hI in
/-- The program written for the pieces. -/
theorem m2Wy_facts : (∃ more, (r.m2Wy d).1 = r.program ++ more) ∧ Backward (r.m2Wy d).1 ∧
    (intervalPieces (r.m2Fz d) ≠ [] → (r.m2Wy d).2 < (r.m2Wy d).1.length) := by
  unfold Record.m2Wy m2Write
  split
  · exact ⟨⟨[], by simp⟩, hI.backward, fun h => absurd ‹_› h⟩
  · rename_i hne
    obtain ⟨h₁, h₂, h₃, -, -⟩ := writePieces_spec hI.backward _ hne (m2Pieces_below hI)
    exact ⟨h₁, h₂, fun _ => h₃⟩

/-- The merged tree of the contraction before its normal form. -/
def Record.m2Mg (r : Record) (d : ℕ) : RTree :=
  m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d) (r.m2Tx' d)

include hI hx hx' in
/-- **The merged tree before its normal form** refers to the program written for the pieces, has its keys below the
next fresh key and its readout leaves fitting. -/
theorem m2Merge_facts :
    (r.m2Mg d).NodesBelow (r.m2Wy d).1.length ∧ (∀ κ ∈ (r.m2Mg d).keys, κ < 2 * r.keyBound + 1) ∧
      (r.m2Mg d).ReadoutsFit (r.m2Wy d).1 := by
  obtain ⟨⟨more, hm⟩, -, hy⟩ := m2Wy_facts (d := d) hI
  have tx := treeAt_trees hx
  have tx' := treeAt_trees hx'
  obtain ⟨b₁, f₁, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.m2Ra d) (hI.treesBelow _ tx)
    (hI.fit _ tx)
  obtain ⟨b₂, f₂, -⟩ := rerootAt_facts (r := r) (ws := r.program) r.keyBound (r.graph.R (r.graph.L (r.m2z d)))
    (hI.treesBelow _ tx') (hI.fit _ tx')
  have hlen : r.program.length ≤ (r.m2Wy d).1.length := by rw [hm, List.length_append]; omega
  have g₁ : (r.m2Tx d).ReadoutsFit (r.m2Wy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hI.backward _ b₁ f₁
  have g₂ : (r.m2Tx' d).ReadoutsFit (r.m2Wy d).1 := by
    rw [hm]; exact RTree.readoutsFit_of_append _ _ hI.backward _ b₂ f₂
  have k₁ := rerootAt_keys hx
  have k₂ := rerootAt_keys hx'
  unfold Record.m2Mg m2Merge
  split
  · refine ⟨⟨RTree.nodesBelow_le hlen _ b₁, RTree.nodesBelow_le hlen _ b₂, trivial⟩, fun κ hκ => ?_, ⟨g₁, g₂, trivial⟩⟩
    simp only [RTree.keys, RForest.keys, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with hκ | hκ
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega
  · rename_i hne
    refine ⟨⟨⟨hy hne, RTree.nodesBelow_le hlen _ b₁⟩, RTree.nodesBelow_le hlen _ b₂, trivial⟩, fun κ hκ => ?_,
      ⟨g₁, g₂, trivial⟩⟩
    simp only [m2Raw, RTree.keys, RForest.keys, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hκ
    rcases hκ with (rfl | hκ) | hκ
    · omega
    · have := k₁ κ hκ; omega
    · have := k₂ κ hκ; omega

include hI hx hx' in
/-- **The normal form of the merged tree**: the program grows and refers backwards, and the tree refers to it with
its readout leaves fitting; it is in normal form or a leg that ends nowhere. -/
theorem m2Nf_facts (Kt : OpenKit) :
    (∃ more, (r.m2Nf d).2.1.1 = (r.m2Wy d).1 ++ more) ∧ Backward (r.m2Nf d).2.1.1 ∧
      (r.m2Nf d).1.NodesBelow (r.m2Nf d).2.1.1.length ∧ (r.m2Nf d).1.ReadoutsFit (r.m2Nf d).2.1.1 ∧
      ((r.m2Nf d).1.Normal ∨ (r.m2Nf d).1 = .equality .nil) := by
  obtain ⟨-, hB, -⟩ := m2Wy_facts (d := d) hI
  obtain ⟨a₁, a₂, a₃⟩ := m2Merge_facts hI hx hx'
  obtain ⟨o, n₁, -, n₃, -⟩ := RTree.norm_spec Kt false (r.m2Mg d) ((r.m2Wy d).1, 2 * r.keyBound + 1) hB a₁ a₂ a₃
  exact ⟨o.grow, o.backward, n₁, n₃, (RTree.norm_normal' _ _).symm⟩

/-! ## The fields -/

include h in
/-- **The vertex trees after the contraction.** -/
theorem m2Core_vertexTrees : r'.vertexTrees =
    (rankBelow (r.graph.m2Keep (r.m2z d)) (r.m2Ra d), (r.m2Nf d).1) ::
      (r.vertexTrees.filter fun v => !(r.atVertex v.1 (r.graph.R (r.m2z d)) || v.1 == r.m2z d ||
        r.atVertex v.1 (r.graph.R (r.graph.L (r.m2z d))))).map fun v =>
          (rankBelow (r.graph.m2Keep (r.m2z d)) v.1, v.2) := by
  unfold m2Core at h
  simp only [Option.some.injEq] at h
  subst h
  rfl

include h in
/-- **The trees after the contraction**: the merged tree, or a tree of the record, or (in the moved interval) a leg
that ends nowhere. -/
theorem m2Core_trees_cases : ∀ t ∈ r'.trees, t = (r.m2Nf d).1 ∨ t ∈ r.trees ∨ t = .equality .nil := by
  intro t ht
  simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
  rcases ht with ⟨v, hv, hvt⟩ | ⟨s, hs, u, hu, hut⟩
  · rw [m2Core_vertexTrees h] at hv
    simp only [List.mem_cons, List.mem_map] at hv
    rcases hv with hv | ⟨w, hw, hwv⟩
    · left; rw [← hvt, hv]
    · right; left
      rw [← hvt, ← hwv]
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact Or.inl ⟨w, List.mem_of_mem_filter hw, rfl⟩
  · rw [m2Core_stretches h] at hs
    simp only [List.mem_map] at hs
    obtain ⟨i, -, his⟩ := hs
    rw [← his] at hu
    simp only [List.mem_append] at hu
    rw [← hut]
    rcases hu with hu | hu
    · exact Or.inr (Or.inl (stretchOf_trees i u hu))
    · split at hu
      · rcases m2Fz_trees u hu with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr h')
      · simp at hu

include hI h hx hx' in
/-- **The program after the contraction refers backwards.** -/
theorem m2Core_backward (Kt : OpenKit) : Backward r'.program := by
  rw [m2Core_program_eq h]; exact (m2Nf_facts hI hx hx' Kt).2.1

include hI h hx hx' in
/-- **The program after the contraction has nonempty strings.** -/
theorem m2Core_wordsNonempty (Kt : OpenKit) : ∀ p < r'.program.length, r'.program.word p ≠ [] :=
  words_nonempty_of_noEmpty (m2Core_backward hI h hx hx' Kt)
    (m2Core_noEmpty h (noEmpty_of_words_nonempty hI.wordsNonempty))

include hI h hx hx' in
/-- **The trees after the contraction refer to the program.** -/
theorem m2Core_treesBelow (Kt : OpenKit) : ∀ t ∈ r'.trees, t.NodesBelow r'.program.length := by
  have hle := (m2Core_extends h).programLength_le
  intro t ht
  rcases m2Core_trees_cases h t ht with rfl | ht | rfl
  · rw [m2Core_program_eq h]; exact (m2Nf_facts hI hx hx' Kt).2.2.1
  · exact RTree.nodesBelow_le hle _ (hI.treesBelow t ht)
  · trivial

include hI h hx hx' in
/-- **The readout leaves of the trees after the contraction fit their strings.** -/
theorem m2Core_fit (Kt : OpenKit) : ∀ t ∈ r'.trees, t.ReadoutsFit r'.program := by
  obtain ⟨more, hm⟩ := (m2Core_extends h).program
  intro t ht
  rcases m2Core_trees_cases h t ht with rfl | ht | rfl
  · rw [m2Core_program_eq h]; exact (m2Nf_facts hI hx hx' Kt).2.2.2.1
  · rw [hm]; exact RTree.readoutsFit_of_append _ _ hI.backward _ (hI.treesBelow t ht) (hI.fit t ht)
  · trivial

/-- The hanging trees of a stretch are in normal form. -/
theorem stretchOf_normal (hI : RunInvCore K r) (i : ℕ) : ∀ t ∈ r.stretchOf i, t.2.Normal := by
  intro t ht
  unfold Record.stretchOf at ht
  cases hl : r.stretches.lookup i with
  | none => simp [hl] at ht
  | some l =>
    simp only [hl, Option.getD_some] at ht
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
    exact hI.normal.2 (i, l) (by rw [e]; simp) t ht

theorem isEmptyEquality_eq_false {t : RTree} (h : t.isEmptyEquality = false) : t ≠ .equality .nil := by
  rintro rfl; simp [RTree.isEmptyEquality] at h

/-- The tree at a dart that is no leg ending nowhere is in normal form. -/
theorem treeAt_normal (hI : RunInvCore K r) (j : ℕ) (h : (r.treeAt j).2.isEmptyEquality = false) :
    (r.treeAt j).2.Normal := by
  rcases treeAt_tree (r := r) j with ht | ht
  · simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap] at ht
    rcases ht with ⟨v, hv, e⟩ | ⟨s, hs, u, hu, e⟩
    · rcases hI.normal.1 v hv with hn | hn
      · rw [← e]; exact hn
      · exact absurd (e ▸ hn) (isEmptyEquality_eq_false h)
    · rw [← e]; exact hI.normal.2 s hs u hu
  · exact absurd ht (isEmptyEquality_eq_false h)

include hI h hx hx' in
/-- **The trees after the contraction are in normal form**; the merged tree may be a leg that ends nowhere. -/
theorem m2Core_treesNormal (Kt : OpenKit) : r'.TreesNormal := by
  have hnf := (m2Nf_facts hI hx hx' Kt).2.2.2.2
  refine ⟨fun v hv => ?_, fun s hs t ht => ?_⟩
  · rw [m2Core_vertexTrees h, List.mem_cons, List.mem_map] at hv
    rcases hv with hv | ⟨w, hw, hwv⟩
    · rw [hv]; exact hnf
    · rw [← hwv]; exact hI.normal.1 w (List.mem_of_mem_filter hw)
  · rw [m2Core_stretches h, List.mem_map] at hs
    obtain ⟨i, -, his⟩ := hs
    rw [← his] at ht
    simp only [List.mem_append] at ht
    rcases ht with ht | ht
    · exact stretchOf_normal hI i t ht
    · split at ht
      · rcases mem_m2Fz ht with ht | ⟨ht, hd⟩ | ht
        · exact stretchOf_normal hI _ t ht
        · rw [ht]; exact treeAt_normal hI _ hd
        · exact stretchOf_normal hI _ t ht
      · simp at ht

theorem ENode.nodesBelow_le {b b' : ℕ} (hb : b ≤ b') : ∀ e : ENode, e.NodesBelow b → e.NodesBelow b'
  | .fixed _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .cup p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .placeCup p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .close _ _ p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .ident p, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .fixedMap _ s g, h => ⟨fun p hp => by have := h.1 p hp; omega, fun p hp => by have := h.2 p hp; omega⟩
  | .transport p _ _, h => by simp only [ENode.NodesBelow] at h ⊢; omega
  | .detached t _, h => RTree.nodesBelow_le hb t h
  | .juxt _ _, _ => trivial
  | .rotate _ _, _ => trivial
  | .apply _ _, _ => trivial
  | .scalar _ _, _ => trivial
  | .mtensor _ _, _ => trivial
  | .mcomp _ _, _ => trivial
  | .bend _ _, _ => trivial
  | .rotMap _ _ _ _, _ => trivial

include hI h in
/-- **The expressions after the contraction refer to the program.** -/
theorem m2Core_exprsBelow : ∀ e ∈ r'.exprs, e.NodesBelow r'.program.length := by
  have hle := (m2Core_extends h).programLength_le
  have hps := m2Pn_below hI h
  have hmem : ∀ (a i n : ℕ) (e : ENode), e ∈ cupChain (r.m2Nf d).2.1.1 (r.m2Pn d) a i n →
      e.NodesBelow r'.program.length := by
    intro a i n e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rw [getElem_cupChain]
    exact hps _ (List.getElem_mem _)
  intro e he
  rw [m2Core_exprs h, List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact ENode.nodesBelow_le hle e (hI.exprsBelow e he)
  · exact hmem _ _ _ e he
  · exact hmem _ _ _ e he

end SymPlGH.Paper.Section14Record
