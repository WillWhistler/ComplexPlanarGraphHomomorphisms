module

public import SymPlGH.Paper.Section14RecordProgramOpsM2TokensCore
public import SymPlGH.Paper.Section14RecordMoveM2Counts

/-!
# The numbers of a record and of the parts of the contraction read on it (proof of Lemma 14.23)

The tokens of a record at most `Y` give its numbers at most `Y` field by field (`Record.Old`, `old_of_tokens`): the
dart code, the trees, the stretches, the faces with their items, the program, the expressions and the forms. On such
a record the bound of the keys is at most `Y + 1` (`keyBound_le`), the trees read by the contraction have their
numbers at most `Y` (`treeAt_payload`, `m2Interval_payload`), and re-rooted at most `2 Y + 1` (`rerootAt_payload`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The numbers of a record field by field are at most `Y`.** -/
structure Record.Old (Y : ℕ) (r : Record) : Prop where
  count : r.graph.count ≤ Y
  left : ∀ x ∈ r.graph.left, x ≤ Y
  right : ∀ x ∈ r.graph.right, x ≤ Y
  names : ∀ x ∈ r.graph.cornerNames, x ≤ Y
  vlen : r.vertexTrees.length ≤ Y
  vtree : ∀ v ∈ r.vertexTrees, v.1 ≤ Y ∧ AllLe Y v.2.code
  slen : r.stretches.length ≤ Y
  stretch : ∀ s ∈ r.stretches, s.1 ≤ Y ∧ s.2.length ≤ Y ∧ ∀ t ∈ s.2, AllLe Y t.2.code
  flen : r.faces.length ≤ Y
  face : ∀ f ∈ r.faces, f.1.length ≤ Y ∧ (∀ i ∈ f.1, i ≤ Y) ∧ f.2.1.length ≤ Y ∧
    (∀ l ∈ f.2.1, l.length ≤ Y ∧ ∀ it ∈ l, it.key ≤ Y ∧ it.node ≤ Y) ∧ f.2.2 ≤ Y
  plen : r.program.length ≤ Y
  prog : ∀ w ∈ r.program, AllLe Y (wordNodeCode w)
  elen : r.exprs.length ≤ Y
  expr : ∀ e ∈ r.exprs, AllLe Y e.code
  blen : r.forms.length ≤ Y
  form : ∀ fm ∈ r.forms, AllLe Y fm.code
  q : r.q ≤ Y

theorem allLe_listCode_nat {X : ℕ} {l : List ℕ} : AllLe X (listCode natCode l) ↔ l.length ≤ X ∧ ∀ x ∈ l, x ≤ X := by
  rw [allLe_listCode]; simp

theorem old_of_tokens {Y : ℕ} {r : Record} (h : AllLe Y r.tokens) : r.Old Y := by
  rw [tokens_allLe_iff] at h
  obtain ⟨hg, hv, hs, hf, hp, he, hb, hq⟩ := h
  simp only [DartCode.code, allLe_pairCode, allLe_natCode] at hg
  obtain ⟨hc, hl, hr, -, -, hn⟩ := hg
  rw [allLe_listCode_nat] at hl hr hn
  rw [allLe_listCode] at hv hs hf hp he hb
  refine ⟨hc, hl.2, hr.2, hn.2, hv.1, fun v hv' => ?_, hs.1, fun s hs' => ?_, hf.1, fun f hf' => ?_, hp.1, hp.2,
    he.1, he.2, hb.1, hb.2, hq⟩
  · have := hv.2 v hv'; simp only [allLe_pairCode, allLe_natCode] at this; exact this
  · have := hs.2 s hs'
    simp only [allLe_pairCode, allLe_natCode] at this
    rw [allLe_listCode] at this
    refine ⟨this.1, this.2.1, fun t ht => ?_⟩
    have := this.2.2 t ht; simp only [allLe_pairCode] at this; exact this.2
  · have := hf.2 f hf'
    simp only [allLe_pairCode, allLe_natCode] at this
    obtain ⟨h1, h2, h3⟩ := this
    rw [allLe_listCode_nat] at h1
    rw [allLe_listCode] at h2
    refine ⟨h1.1, h1.2, h2.1, fun l hl' => ?_, h3⟩
    have := h2.2 l hl'
    rw [allLe_listCode] at this
    exact ⟨this.1, fun it hit => ritem_of_allLe (this.2 it hit)⟩

namespace Record.Old

variable {Y : ℕ} {r : Record} (h : r.Old Y)
include h

theorem L_le (i : ℕ) : r.graph.L i ≤ Y := by
  unfold DartCode.L
  rw [List.getD_eq_getElem?_getD]
  rcases e : r.graph.left[i]? with _ | x
  · simp
  · simpa using h.left x (List.mem_of_getElem? e)

theorem R_le (i : ℕ) : r.graph.R i ≤ Y := by
  unfold DartCode.R
  rw [List.getD_eq_getElem?_getD]
  rcases e : r.graph.right[i]? with _ | x
  · simp
  · simpa using h.right x (List.mem_of_getElem? e)

theorem name_le (i : ℕ) : r.graph.cornerNames.getD i 0 ≤ Y := by
  rw [List.getD_eq_getElem?_getD]
  rcases e : r.graph.cornerNames[i]? with _ | x
  · simp
  · simpa using h.names x (List.mem_of_getElem? e)

theorem tree_payload : ∀ t ∈ r.rtrees, t.Payload Y := by
  intro t ht
  unfold Record.rtrees at ht
  rcases List.mem_append.1 ht with ht | ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ht
    exact payload_of_code _ (h.vtree v hv).2
  · obtain ⟨s, hs, ht'⟩ := List.mem_flatMap.1 ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht'
    exact payload_of_code _ ((h.stretch s hs).2.2 u hu)

end Record.Old

mutual
theorem keys_payload {P : ℕ} : ∀ t : RTree, t.Payload P → ∀ k ∈ t.keys, k ≤ P
  | .equality cs, h => keys_forest_payload cs h
  | .crossing key _ _ c, h => by
      intro k hk
      simp only [RTree.keys, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact h.1
      · exact keys_payload c h.2.2 k hk
  | .readout key _ _ _, h => by intro k hk; simp only [RTree.keys, List.mem_singleton] at hk; subst hk; exact h.1
  | .corner _, _ => by simp [RTree.keys]

theorem keys_forest_payload {P : ℕ} : ∀ cs : RForest, cs.Payload P → ∀ k ∈ cs.keys, k ≤ P
  | .nil, _ => by simp [RForest.keys]
  | .cons t rest, h => by
      intro k hk
      simp only [RForest.keys, List.mem_append] at hk
      rcases hk with hk | hk
      · exact keys_payload t h.1 k hk
      · exact keys_forest_payload rest h.2 k hk
end

theorem foldr_max_le {l : List ℕ} {Y : ℕ} (h : ∀ x ∈ l, x ≤ Y) : l.foldr max 0 ≤ Y := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem rerootAt_nodes_le (r : Record) (j : ℕ) : (r.rerootAt r.keyBound j).nodes ≤ r.treeNodes + 2 := by
  have h1 := r.treeAt_nodes_le j
  unfold Record.rerootAt
  split_ifs
  · omega
  · have := rerootIn_nodes_le r.keyBound (r.graph.cornerNames.getD j 0) (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0))
    simp only [RTree.nodes] at this; omega

namespace Record.Old

variable {Y : ℕ} {r : Record} (h : r.Old Y)
include h

/-- **The bound of the keys is at most `Y + 1`.** -/
theorem keyBound_le : r.keyBound ≤ Y + 1 := by
  unfold Record.keyBound Record.usedKeys
  have : ∀ x ∈ r.rtrees.flatMap RTree.keys ++ (r.faces.flatMap fun f => f.2.1.flatten).map RItem.key, x ≤ Y := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨t, ht, hk⟩ := List.mem_flatMap.1 hx
      exact keys_payload t (h.tree_payload t ht) x hk
    · obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
      obtain ⟨f, hf, hit⟩ := List.mem_flatMap.1 hit
      obtain ⟨l, hl, hit⟩ := List.mem_flatten.1 hit
      exact (((h.face f hf).2.2.2.1 l hl).2 it hit).1
  have := foldr_max_le this
  omega

theorem treeAt_payload (j : ℕ) : (r.treeAt j).2.Payload Y := by
  unfold Record.treeAt
  rcases e : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with _ | v
  · simp only [e, Option.getD_none]; exact trivial
  · simp only [e, Option.getD_some]
    exact payload_of_code _ (h.vtree v (List.mem_of_find?_eq_some e)).2

theorem treeAt_code (j : ℕ) : AllLe Y (r.treeAt j).2.code := by
  unfold Record.treeAt
  rcases e : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with _ | v
  · simp only [e, Option.getD_none]; simp [RTree.code, RForest.code, RForest.length, AllLe]
  · simp only [e, Option.getD_some]
    exact (h.vtree v (List.mem_of_find?_eq_some e)).2

/-- **The re-rooted tree has its numbers at most `2 Y + 1`.** -/
theorem rerootAt_payload (j : ℕ) : (r.rerootAt r.keyBound j).Payload (2 * Y + 1) := by
  have hB := h.keyBound_le
  unfold Record.rerootAt
  split_ifs
  · exact (h.treeAt_payload j).mono (by omega)
  · have := rerootIn_payload (b := r.keyBound) (k := r.graph.cornerNames.getD j 0) (r.treeAt j).2
      (.corner (r.graph.cornerNames.getD (r.treeAt j).1 0)) (h.treeAt_payload j)
      (show (RTree.corner _).Payload _ by
        show r.graph.cornerNames.getD (r.treeAt j).1 0 ≤ r.keyBound + Y
        have := h.name_le (r.treeAt j).1; omega)
    exact this.mono (by omega)

theorem stretchOf_old (i : ℕ) : (r.stretchOf i).length ≤ Y ∧ ∀ t ∈ r.stretchOf i, AllLe Y t.2.code := by
  unfold Record.stretchOf
  rcases e : r.stretches.lookup i with _ | s
  · simp
  · simp only [Option.getD_some]
    obtain ⟨l₁, l₂, el, -⟩ := List.lookup_eq_some_iff.1 e
    have hm : (i, s) ∈ r.stretches := by rw [el]; simp
    exact ⟨(h.stretch _ hm).2.1, (h.stretch _ hm).2.2⟩

/-- **The trees of the moved interval have their numbers at most `Y`.** -/
theorem m2Interval_trees (z : ℕ) : (r.m2Interval z).length ≤ 2 * Y + 1 ∧ ∀ t ∈ r.m2Interval z, AllLe Y t.2.code := by
  obtain ⟨a1, a2⟩ := h.stretchOf_old (r.graph.R z)
  obtain ⟨b1, b2⟩ := h.stretchOf_old (r.graph.L z)
  unfold Record.m2Interval
  refine ⟨by split_ifs <;> simp <;> omega, fun t ht => ?_⟩
  simp only [List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · exact a2 t ht
  · split_ifs at ht
    · simp at ht
    · simp only [List.mem_singleton] at ht; subst ht; exact h.treeAt_code z
  · exact b2 t ht

end Record.Old

end SymPlGH.Paper.Section14Record
