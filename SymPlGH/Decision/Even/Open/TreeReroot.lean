module

public import SymPlGH.Decision.Even.Open.StateInv

/-!
# Re-rooted trees: words, well-formedness and decoders

Section 14 (inverses move a strip in the other direction): a root
tree seen from one of its leaves (`CTree.rerootIn`) is again a well-formed tree (`CTree.WF_rerootIn`) with the same
decoders (`CTree.DecsIn_rerootIn`), and its contour word is the old contour word rotated to that leaf, cut where the
contour of legs is cut (`CTree.word_rerootIn`): a strip on the path is read from its other side, through the dual of
its word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- Magic blocks on a word are magic blocks on its dual word. -/
theorem onWord_dualWord {letters : List ℕ} {W : Word} (h : MagicBlocks.OnWord letters W) :
    MagicBlocks.OnWord letters (WordNode.dualWord W) := by
  intro x hx
  simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

/-- The dual word has the length of the word. -/
theorem dualWord_length (W : Word) : (WordNode.dualWord W).length = W.length := by
  simp [WordNode.dualWord]

/-- Taking the dual word twice gives the word back. -/
alias dualWord_involutive := SymPlGH.Record.Direct.dualWord_dualWord

variable (K : StrandKit) {letters : List ℕ}

/-- The forest of a list of trees is well formed exactly when every tree is. -/
theorem CForest.WF_ofList : ∀ ts : List CTree, (CForest.ofList ts).WF K letters ↔ ∀ t ∈ ts, t.WF K letters
  | [] => by simp [CForest.ofList, CForest.WF]
  | t :: ts => by simp [CForest.ofList, CForest.WF, CForest.WF_ofList ts]

/-- A forest is well formed exactly when each of its trees is. -/
theorem CForest.WF_toList : ∀ cs : CForest, cs.WF K letters ↔ ∀ t ∈ cs.toList, t.WF K letters
  | .nil => by simp [CForest.toList, CForest.WF]
  | .cons t rest => by simp [CForest.toList, CForest.WF, CForest.WF_toList rest]

/-- The word of the forest of a list of trees is the concatenation of their words. -/
theorem CForest.word_ofList : ∀ ts : List CTree, (CForest.ofList ts).word K = ts.flatMap (CTree.word K)
  | [] => rfl
  | t :: ts => by simp only [CForest.ofList, CForest.word, List.flatMap_cons, CForest.word_ofList ts]

/-- The word of a forest is the words of its trees. -/
theorem CForest.word_eq_flatMap : ∀ cs : CForest, cs.word K = cs.toList.flatMap (CTree.word K)
  | .nil => rfl
  | .cons t rest => by simp only [CForest.word, CForest.toList, List.flatMap_cons, CForest.word_eq_flatMap rest]

/-- The forest of a list of trees has its decoders in a list exactly when every tree does. -/
theorem CForest.DecsIn_ofList (ds : List ℕ) : ∀ ts : List CTree, (CForest.ofList ts).DecsIn ds ↔ ∀ t ∈ ts, t.DecsIn ds
  | [] => by simp [CForest.ofList, CForest.DecsIn]
  | t :: ts => by simp [CForest.ofList, CForest.DecsIn, CForest.DecsIn_ofList ds ts]

/-- A forest has its decoders in a list exactly when each of its trees has. -/
theorem CForest.DecsIn_toList (ds : List ℕ) : ∀ cs : CForest, cs.DecsIn ds ↔ ∀ t ∈ cs.toList, t.DecsIn ds
  | .nil => by simp [CForest.toList, CForest.DecsIn]
  | .cons t rest => by simp [CForest.toList, CForest.DecsIn, CForest.DecsIn_toList ds rest]

mutual
/-- **A re-rooted tree is well formed** when the tree and the attached tree are. -/
theorem CTree.WF_rerootIn (k : ℕ) : ∀ (t H : CTree), H.WF K letters → t.WF K letters →
    (t.rerootIn k H).WF K letters
  | .copy cs, H, hH, hw => by
      simp only [CTree.rerootIn]
      exact CForest.WF_rerootIn k cs [] H hH (by simpa only [CTree.WF] using hw) (by simp)
  | .strip W a b c, H, hH, hw => by
      obtain ⟨ha, hb, hW, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
          c.WF K letters := by simpa only [CTree.WF] using hw
      simp only [CTree.rerootIn]
      refine CTree.WF_rerootIn k c _ ?_ hc
      simp only [CTree.WF]
      exact ⟨by rw [dualWord_length]; exact hb, by rw [dualWord_length]; exact ha, onWord_dualWord hW, hH⟩
  | .decoder _ _, H, hH, _ => by simpa only [CTree.rerootIn] using hH
  | .leaf _, H, hH, _ => by simpa only [CTree.rerootIn] using hH

/-- A re-rooted forest is well formed. -/
theorem CForest.WF_rerootIn (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) (H : CTree), H.WF K letters →
    cs.WF K letters → (∀ u ∈ pre, u.WF K letters) → (cs.rerootIn k H pre).WF K letters
  | .nil, _, H, hH, _, _ => by simpa only [CForest.rerootIn] using hH
  | .cons t rest, pre, H, hH, hw, hpre => by
      obtain ⟨ht, hr⟩ : t.WF K letters ∧ rest.WF K letters := by simpa only [CForest.WF] using hw
      simp only [CForest.rerootIn]
      split_ifs with hk
      · refine CTree.WF_rerootIn k t _ ?_ ht
        simp only [CTree.WF]
        refine (CForest.WF_ofList K _).mpr fun u hu => ?_
        rcases List.mem_append.mp hu with hu | hu
        · exact (CForest.WF_toList K rest).mp hr u hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact hH
          · exact hpre u (List.mem_reverse.mp hu)
      · exact CForest.WF_rerootIn k rest (t :: pre) H hH hr fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ht
          · exact hpre u hu
end

mutual
/-- **A re-rooted tree has the decoders of the tree and of the attached tree.** -/
theorem CTree.DecsIn_rerootIn (ds : List ℕ) (k : ℕ) : ∀ (t H : CTree), H.DecsIn ds → t.DecsIn ds →
    (t.rerootIn k H).DecsIn ds
  | .copy cs, H, hH, hw => by
      simp only [CTree.rerootIn]
      exact CForest.DecsIn_rerootIn ds k cs [] H hH (by simpa only [CTree.DecsIn] using hw) (by simp)
  | .strip W a b c, H, hH, hw => by
      simp only [CTree.rerootIn]
      exact CTree.DecsIn_rerootIn ds k c _ (by simpa only [CTree.DecsIn] using hH)
        (by simpa only [CTree.DecsIn] using hw)
  | .decoder _ _, H, hH, _ => by simpa only [CTree.rerootIn] using hH
  | .leaf _, H, hH, _ => by simpa only [CTree.rerootIn] using hH

/-- A re-rooted forest has the decoders of the forest, of the passed trees and of the attached tree. -/
theorem CForest.DecsIn_rerootIn (ds : List ℕ) (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) (H : CTree),
    H.DecsIn ds → cs.DecsIn ds → (∀ u ∈ pre, u.DecsIn ds) → (cs.rerootIn k H pre).DecsIn ds
  | .nil, _, H, hH, _, _ => by simpa only [CForest.rerootIn] using hH
  | .cons t rest, pre, H, hH, hw, hpre => by
      obtain ⟨ht, hr⟩ : t.DecsIn ds ∧ rest.DecsIn ds := by simpa only [CForest.DecsIn] using hw
      simp only [CForest.rerootIn]
      split_ifs with hk
      · refine CTree.DecsIn_rerootIn ds k t _ ?_ ht
        simp only [CTree.DecsIn]
        refine (CForest.DecsIn_ofList ds _).mpr fun u hu => ?_
        rcases List.mem_append.mp hu with hu | hu
        · exact (CForest.DecsIn_toList ds rest).mp hr u hu
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact hH
          · exact hpre u (List.mem_reverse.mp hu)
      · exact CForest.DecsIn_rerootIn ds k rest (t :: pre) H hH hr fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ht
          · exact hpre u hu
end

/-- The legs read before a run of well-formed trees are as many as the letters of their words. -/
theorem itemLegs_flatMap_length (l : List CTree) (hl : ∀ u ∈ l, u.WF K letters) :
    (itemLegs (l.flatMap CTree.items)).length = (l.flatMap (CTree.word K)).length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [List.flatMap_cons, itemLegs_append, List.length_append]
    rw [ih fun v hv => hl v (List.mem_cons_of_mem _ hv)]
    congr 1
    rw [itemLegs, ← CTree.legs_eq_items]
    exact CTree.legs_length (K := K) letters u (hl u List.mem_cons_self)

mutual
/-- **The word of a re-rooted tree is the rotated word**: if the leaf `k` cuts the contour of `t` into `P` and `Q`, the
contour word of `t` is cut into `WP` (with as many letters as `P` has legs) and `WQ`, and the tree seen from `k` reads
`Q`, the attached tree, `P` in its contour and `WQ`, the attached tree's word, `WP` in its word. -/
theorem CTree.word_rerootIn (k : ℕ) : ∀ (t H : CTree), t.WF K letters → k ∈ t.leaves →
    ∃ P Q WP WQ, t.items = P ++ Sum.inr k :: Q ∧ (t.rerootIn k H).items = Q ++ H.items ++ P ∧
      t.word K = WP ++ WQ ∧ (t.rerootIn k H).word K = WQ ++ H.word K ++ WP ∧ (itemLegs P).length = WP.length
  | .copy cs, H, hw, hk => by
      obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CForest.word_rerootIn k cs [] H
        (by simpa only [CTree.WF] using hw) (by simp) (by simpa only [CTree.leaves] using hk)
      refine ⟨P, Q, WP, WQ, ?_, ?_, ?_, ?_, e₅⟩
      · simpa only [CTree.items, List.reverse_nil, List.flatMap_nil, List.nil_append] using e₁
      · simpa only [CTree.rerootIn] using e₂
      · simpa only [CTree.word, List.reverse_nil, List.flatMap_nil, List.nil_append] using e₃
      · simpa only [CTree.rerootIn] using e₄
  | .strip W a b c, H, hw, hk => by
      obtain ⟨ha, hb, hW, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
          c.WF K letters := by simpa only [CTree.WF] using hw
      obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CTree.word_rerootIn k c
        (.strip (WordNode.dualWord W) b a H) hc (by simpa only [CTree.leaves] using hk)
      refine ⟨a.map Sum.inl ++ P, Q ++ b.map Sum.inl, WordNode.dualWord W ++ WP, WQ ++ W, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [CTree.items, e₁, List.append_assoc, List.cons_append]
      · simp only [CTree.rerootIn, e₂, CTree.items, List.append_assoc]
      · simp only [CTree.word, e₃, List.append_assoc]
      · simp only [CTree.rerootIn, e₄, CTree.word, dualWord_involutive, List.append_assoc]
      · simp only [itemLegs_append, itemLegs_map_inl, List.length_append, e₅, dualWord_length, ha]
  | .decoder _ _, _, _, hk => by simp [CTree.leaves] at hk
  | .leaf j, H, _, hk => by
      have hj : j = k := by
        simp only [CTree.leaves, List.mem_singleton] at hk
        exact hk.symm
      subst hj
      exact ⟨[], [], [], [], by simp [CTree.items], by simp [CTree.rerootIn], by simp [CTree.word],
        by simp [CTree.rerootIn], rfl⟩

/-- The word of a re-rooted forest, the trees `pre` before it already passed. -/
theorem CForest.word_rerootIn (k : ℕ) : ∀ (cs : CForest) (pre : List CTree) (H : CTree), cs.WF K letters →
    (∀ u ∈ pre, u.WF K letters) → k ∈ cs.leaves →
    ∃ P Q WP WQ, pre.reverse.flatMap CTree.items ++ cs.items = P ++ Sum.inr k :: Q ∧
      (cs.rerootIn k H pre).items = Q ++ H.items ++ P ∧
      pre.reverse.flatMap (CTree.word K) ++ cs.word K = WP ++ WQ ∧
      (cs.rerootIn k H pre).word K = WQ ++ H.word K ++ WP ∧ (itemLegs P).length = WP.length
  | .nil, _, _, _, _, hk => by simp [CForest.leaves] at hk
  | .cons t rest, pre, H, hw, hpre, hk => by
      obtain ⟨ht, hr⟩ : t.WF K letters ∧ rest.WF K letters := by simpa only [CForest.WF] using hw
      simp only [CForest.rerootIn]
      by_cases hkt : k ∈ t.leaves
      · simp only [hkt, ↓reduceIte]
        obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CTree.word_rerootIn k t
          (.copy (CForest.ofList (rest.toList ++ H :: pre.reverse))) ht hkt
        refine ⟨pre.reverse.flatMap CTree.items ++ P, Q ++ rest.items,
          pre.reverse.flatMap (CTree.word K) ++ WP, WQ ++ rest.word K, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [CForest.items, e₁, List.append_assoc, List.cons_append]
        · simp only [e₂, CTree.items, CForest.items_ofList, List.flatMap_append, List.flatMap_cons,
            ← CForest.items_eq_flatMap, List.append_assoc]
        · simp only [CForest.word, e₃, List.append_assoc]
        · simp only [e₄, CTree.word, CForest.word_ofList, List.flatMap_append, List.flatMap_cons,
            ← CForest.word_eq_flatMap, List.append_assoc]
        · rw [itemLegs_append, List.length_append, List.length_append, e₅,
            itemLegs_flatMap_length K _ fun u hu => hpre u (List.mem_reverse.mp hu)]
      · simp only [hkt, ↓reduceIte]
        have hk' : k ∈ rest.leaves := by
          simp only [CForest.leaves, List.mem_append] at hk
          exact hk.resolve_left hkt
        obtain ⟨P, Q, WP, WQ, e₁, e₂, e₃, e₄, e₅⟩ := CForest.word_rerootIn k rest (t :: pre) H hr
          (fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact ht
            · exact hpre u hu) hk'
        refine ⟨P, Q, WP, WQ, ?_, e₂, ?_, e₄, e₅⟩
        · rw [← e₁, flatMap_reverse_cons]
          simp only [CForest.items, List.append_assoc]
        · rw [← e₃, flatMap_reverse_cons]
          simp only [CForest.word, List.append_assoc]
end

end SymPlGH.Decision.Even.Open
