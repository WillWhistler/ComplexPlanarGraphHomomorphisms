module

public import SymPlGH.Paper.Section14RecordMoveM2InvRunExprs

/-!
# The items of the expressions after the contraction (Lemma 14.8 on records, proof of Lemma 14.23)

The trees of the moved interval are trees of the record (`m2Fz_trees`), so their pieces are nodes of the program
(`m2Pieces_below`), and the nodes of the pieces lie on the program after the move (`m2Pn_below`). With the cut of the
items of the content of the face of `ra` at the letter of the cups (`hcut`), both chains of cups are typed, so the
record after the move is well typed (`m2Core_wellTyped`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {K : RecordKit} {r r' : Record} {d : ℕ}

/-! ## The pieces -/

mutual
theorem RTree.pieces_below {b : ℕ} : ∀ t : RTree, t.NodesBelow b → ∀ x ∈ t.pieces, x.1 < b
  | .equality cs, h => RForest.pieces_below cs h
  | .crossing _ p _ c, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact h.1
    · exact RTree.pieces_below c h.2 x hx
    · exact h.1
  | .readout _ _ p _, h => by
    intro x hx
    simp only [RTree.pieces, List.mem_singleton] at hx
    subst hx; exact h
  | .corner _, _ => by simp [RTree.pieces]

theorem RForest.pieces_below {b : ℕ} : ∀ cs : RForest, cs.NodesBelow b → ∀ x ∈ cs.pieces, x.1 < b
  | .nil, _ => by simp [RForest.pieces]
  | .cons t rest, h => by
    intro x hx
    simp only [RForest.pieces, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.pieces_below t h.1 x hx
    · exact RForest.pieces_below rest h.2 x hx
end

/-- The trees of a stretch are trees of the record. -/
theorem stretchOf_trees (i : ℕ) : ∀ t ∈ r.stretchOf i, t.2 ∈ r.trees := by
  intro t ht
  unfold Record.stretchOf at ht
  cases hl : r.stretches.lookup i with
  | none => simp [hl] at ht
  | some l =>
    simp only [hl, Option.getD_some] at ht
    have hm : (i, l) ∈ r.stretches := by
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      rw [e]; simp
    simp only [Record.trees, List.mem_append, List.mem_map, List.mem_flatMap]
    exact Or.inr ⟨(i, l), hm, t, ht, rfl⟩

/-- The tree at a dart is a tree of the record, or a leg that ends nowhere. -/
theorem treeAt_tree (j : ℕ) : (r.treeAt j).2 ∈ r.trees ∨ (r.treeAt j).2 = .equality .nil := by
  unfold Record.treeAt
  cases hf : r.vertexTrees.find? (fun v => r.atVertex v.1 j) with
  | none => right; rfl
  | some v =>
    left
    simp only [Option.getD_some, Record.trees, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_of_find?_eq_some hf, rfl⟩

/-- **The trees of the moved interval**: the hanging trees of `R z` and `L z`, and the tree of `z` when it is no leg
that ends nowhere. -/
theorem mem_m2Fz {t : Bool × RTree} (ht : t ∈ r.m2Fz d) : t ∈ r.stretchOf (r.graph.R (r.m2z d)) ∨
    (t.2 = (r.treeAt (r.m2z d)).2 ∧ (r.treeAt (r.m2z d)).2.isEmptyEquality = false) ∨
      t ∈ r.stretchOf (r.graph.L (r.m2z d)) := by
  simp only [Record.m2Fz, Record.m2Interval, List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · exact Or.inl ht
  · split at ht
    · simp at ht
    · rename_i hd
      rw [List.mem_singleton] at ht
      exact Or.inr (Or.inl ⟨by rw [ht], by simpa using hd⟩)
  · exact Or.inr (Or.inr ht)

/-- **The trees of the moved interval** are trees of the record, or a leg that ends nowhere. -/
theorem m2Fz_trees : ∀ t ∈ r.m2Fz d, t.2 ∈ r.trees ∨ t.2 = .equality .nil := by
  intro t ht
  rcases mem_m2Fz ht with ht | ⟨ht, -⟩ | ht
  · exact Or.inl (stretchOf_trees _ t ht)
  · rw [ht]; exact treeAt_tree _
  · exact Or.inl (stretchOf_trees _ t ht)

theorem m2Pieces_below (hI : RunInvCore K r) : ∀ x ∈ intervalPieces (r.m2Fz d), x.1 < r.program.length := by
  intro x hx
  simp only [intervalPieces, List.mem_flatMap] at hx
  obtain ⟨t, ht, hx⟩ := hx
  rcases m2Fz_trees t ht with h | h
  · exact RTree.pieces_below t.2 (hI.treesBelow _ h) x hx
  · rw [h] at hx; simp [RTree.pieces, RForest.pieces] at hx

theorem length_pieceNodes (ws : WordProgram) : ∀ ps : List (ℕ × Bool), (pieceNodes ws ps).length = ps.length
  | [] => rfl
  | x :: ps => by simp [pieceNodes, length_pieceNodesFrom]

/-- **The nodes of the pieces lie on the program after the move.** -/
theorem m2Pn_below (hI : RunInvCore K r) (h : m2Core r d = some r') : ∀ p ∈ r.m2Pn d, p < r'.program.length := by
  intro p hp
  have hpn : r.m2Pn d = pieceNodes r.program (intervalPieces (r.m2Fz d)) := rfl
  rw [hpn] at hp
  have hne : intervalPieces (r.m2Fz d) ≠ [] := by
    intro e; simp [e, pieceNodes] at hp
  have hz := pieceNodes_word hI.backward _ (m2Pieces_below (d := d) hI)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  have hk' : k < (intervalPieces (r.m2Fz d)).length := by
    rw [← length_pieceNodes r.program]; exact hk
  have hmem : ((pieceNodes r.program (intervalPieces (r.m2Fz d)))[k], (intervalPieces (r.m2Fz d))[k]) ∈
      (pieceNodes r.program (intervalPieces (r.m2Fz d))).zip (intervalPieces (r.m2Fz d)) := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [length_pieceNodes]; exact hk', by simp⟩
  have h1 := (hz _ hmem).1
  have hw : (r.m2Wy d).1 = (writePieces r.program (intervalPieces (r.m2Fz d))).1 := by
    simp [Record.m2Wy, m2Write, hne]
  obtain ⟨more, hm⟩ := RTree.norm_grow (m2Merge (intervalPieces (r.m2Fz d)) (2 * r.keyBound) (r.m2Wy d).2 (r.m2Tx d)
    (r.m2Tx' d)) ((r.m2Wy d).1, 2 * r.keyBound + 1)
  rw [m2Core_program_eq h]
  show _ < (r.m2Nf d).2.1.1.length
  simp only [Record.m2Nf] at hm ⊢
  rw [hm, List.length_append, hw]
  exact Nat.lt_add_right _ h1

/-! ## The chains are typed -/

variable (hI : RunInvCore K r) (h : m2Core r d = some r') (hface : ∃ f ∈ r.faces, r.m2Ra d ∈ f.1)
  (hform : ∃ fm ∈ r.forms, fm.node = (r.m2CupFace d).2.2)
  (hcut : ∀ tgt, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) →
    ∃ s, splitItems r.program (r.m2Pos d) tgt = some s)

/-- **An old node keeps its typed items after the move.** -/
theorem old_typed (hO : OldExprs K r) (hE : r.Extends r') {a : ℕ} (ha : a < r.exprs.length)
    {src tgt : List Item} (hl : r.exprLegs K a = some (src, tgt)) :
    r'.exprLegs K a = some (src, tgt) ∧ itemsWord r'.program src = (nodeValue K r' a).src ∧
      itemsWord r'.program tgt = (nodeValue K r' a).tgt ∧ ∀ it ∈ src ++ tgt, it.InProgram r'.program := by
  obtain ⟨src', tgt', he, hs, ht, hon⟩ := hO.typed a ha
  rw [hl] at he
  cases he
  obtain ⟨more, hm⟩ := hE.program
  refine ⟨by rw [exprLegs_extend hO.detached hE hO.backward hO.below (itemsOn_of_wellTyped hO.typed) a ha, hl], ?_, ?_, ?_⟩
  · rw [nodeValue_extend hO.detached hE hO.backward hO.below a ha, hm,
      itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_left _ hit), hs]
  · rw [nodeValue_extend hO.detached hE hO.backward hO.below a ha, hm,
      itemsWord_append_prog _ _ _ fun it hit => hon it (List.mem_append_right _ hit), ht]
  · intro it hit; rw [hm]; exact (hon it hit).append more

/-- The items of the target of the `k`-th cups of the two chains. -/
def m2ChainTgt (s : List Item × List Item) (ps : List ℕ) (k : ℕ) : List Item :=
  s.1 ++ fwdItems (ps.take (k + 1)) ++ dualRevItems (ps.take (k + 1)) ++ s.2

include hI h hface hform hcut in
/-- **The two chains of cups are typed**: the content of the face of `ra` and the map of its form have the same
target items `tgt`, cut at the letter of the cups into `s`; the `k`-th cup on the content has no input and the
target items with the first `k + 1` pieces inserted, the `k`-th cup on the map has the input of the map and the same
target items. -/
theorem m2_chains_typed (hK : K.DetachedLocal) (hne : ∀ p < r'.program.length, r'.program.word p ≠ []) :
    ∃ srcm tgt s, r.exprLegs K (r.m2CupFace d).2.2 = some ([], tgt) ∧ r.exprLegs K (r.m2Form d).map = some (srcm, tgt) ∧
      splitItems r.program (r.m2Pos d) tgt = some s ∧ ∀ k (hk : k < (r.m2Pn d).length),
      (r'.exprLegs K (r.exprs.length + k) = some ([], m2ChainTgt s (r.m2Pn d) k) ∧
        itemsWord r'.program [] = (nodeValue K r' (r.exprs.length + k)).src ∧
        itemsWord r'.program (m2ChainTgt s (r.m2Pn d) k) = (nodeValue K r' (r.exprs.length + k)).tgt ∧
        ∀ it ∈ [] ++ m2ChainTgt s (r.m2Pn d) k, it.InProgram r'.program) ∧
      (r'.exprLegs K (r.exprs.length + (r.m2Pn d).length + k) = some (srcm, m2ChainTgt s (r.m2Pn d) k) ∧
        itemsWord r'.program srcm = (nodeValue K r' (r.exprs.length + (r.m2Pn d).length + k)).src ∧
        itemsWord r'.program (m2ChainTgt s (r.m2Pn d) k) =
          (nodeValue K r' (r.exprs.length + (r.m2Pn d).length + k)).tgt ∧
        ∀ it ∈ srcm ++ m2ChainTgt s (r.m2Pn d) k, it.InProgram r'.program) := by
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  have hE := m2Core_extends h
  obtain ⟨more, hm⟩ := hE.program
  obtain ⟨hc, -⟩ := m2_content_facts hI hface
  obtain ⟨hmap, -, -⟩ := m2_map_facts hI hface hform
  obtain ⟨hfm, hfn⟩ := m2Form_mem hform
  obtain ⟨src, tgt, hlc, hlm⟩ := hI.formItems _ hfm
  rw [hfn] at hlc
  obtain ⟨s, hs⟩ := hcut tgt hlc
  have hon : ∀ it ∈ tgt, it.InProgram r.program := by
    obtain ⟨_, _, he, _, _, hon⟩ := hO.typed _ hc
    rw [hlc] at he; cases he
    exact fun it hit => hon it (List.mem_append_right _ hit)
  have hs' : splitItems r'.program (r.m2Pos d) tgt = some s := by
    rw [hm, splitItems_append' _ _ _ tgt hon]; exact hs
  obtain ⟨c₁, c₂, c₃, c₄⟩ := old_typed hO hE hc hlc
  obtain ⟨m₁, m₂, m₃, m₄⟩ := old_typed hO hE hmap hlm
  have hps := m2Pn_below hI h
  refine ⟨src, tgt, s, hlc, hlm, hs, fun k hk => ⟨?_, ?_⟩⟩
  · exact cupChain_typed r' (r.m2Pn d) (r.m2CupFace d).2.2 (r.m2Pos d) r.exprs.length
      (fun k hk => m2Core_getElem_first h k hk) hc hps hne c₁ c₂ c₃ c₄ hs' k hk
  · exact cupChain_typed r' (r.m2Pn d) (r.m2Form d).map (r.m2Pos d)
      (r.exprs.length + (r.m2Pn d).length) (fun k hk => m2Core_getElem_second h k hk) (by omega) hps hne
      m₁ m₂ m₃ m₄ hs' k hk

include hI h hface hform hcut in
/-- **The record after the contraction is well typed**, when its program has no empty string. -/
theorem m2Core_wellTyped (hK : K.DetachedLocal) (hne : ∀ p < r'.program.length, r'.program.word p ≠ []) :
    r'.WellTyped K := by
  have hO : OldExprs K r := ⟨hI.backward, hI.exprsBelow, hI.typed, hK⟩
  obtain ⟨srcm, tgt, s, -, -, -, hch⟩ := m2_chains_typed hI h hface hform hcut hK hne
  refine wellTyped_extend hO (m2Core_extends h) fun i hold hi => ?_
  rcases m2Core_new_cases h i hi hold with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨_, _, (hch k hk).1⟩
  · exact ⟨_, _, (hch k hk).2⟩

end SymPlGH.Paper.Section14Record
