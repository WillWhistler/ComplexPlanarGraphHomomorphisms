module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedWFace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedUncupStrings

/-!
# The strings of the sides of a stretch (proof of Lemma 14.23)

Along a stretch whose trees of the left side have the nodes of their strings (`leftNodes`), in a record that has the
trees of the right side and the crossings of the trees of the left side (with the inverse passage) as trees, with
distinct keys:

* the near sides of the stretch (`sbStretchNear`) read the string of its contour (`sbStretchNear_words`);
* the far sides of the crossings, the last first (`sbStretchFar`), read the dual of the string of the contour of its
  trees of the left side (`sbStretchFar_words`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

theorem dualList_append_sw (a b : List (ℕ × Bool)) : dualList (a ++ b) = dualList b ++ dualList a := by
  simp [dualList]

/-- **The items of a tree of a record read the string of its contour.** -/
theorem tree_itemWords_sw {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {t : RTree} (ht : t ∈ s.rtrees) :
    t.ritems.flatMap s.itemWord = itemsString s.program t.contour := by
  have := stretch_itemWords hnd [(true, t)] (by simpa using ht)
  simpa [stretchItemsOf, stretchContour] using this

/-- The near side of a crossing with the inverse passage reads the string of its node. -/
theorem itemWord_near_inv_sw {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {κ p : ℕ}
    (hT : RTree.crossing κ p true (.equality .nil) ∈ s.rtrees) :
    s.itemWord ⟨κ, some false, p⟩ = s.program.word p := by
  rw [Record.itemWord_of_tree hnd hT (by simp [RTree.keys])]
  simp [wordOf, RTree.invOf, crossWord, dualWord_dualWord]

/-- The far side of a crossing with the inverse passage reads the dual of the string of its node. -/
theorem itemWord_far_inv_sw {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) {κ p : ℕ}
    (hT : RTree.crossing κ p true (.equality .nil) ∈ s.rtrees) :
    s.itemWord ⟨κ, some true, p⟩ = WordNode.dualWord (s.program.word p) := by
  rw [Record.itemWord_of_tree hnd hT (by simp [RTree.keys])]
  simp [wordOf, RTree.invOf, crossWord]

theorem leftNodes_cons_left_sw (ws : WordProgram) (f : Bool × RTree) (fs : List (Bool × RTree)) (hf : f.1 = false) :
    leftNodes ws (f :: fs) = ((pushAll ws f.2.contour).1 :: (leftNodes (pushAll ws f.2.contour).2 fs).1,
      (leftNodes (pushAll ws f.2.contour).2 fs).2) := by
  simp [leftNodes, hf, stringNode]

theorem leftNodes_cons_right_sw (ws : WordProgram) (f : Bool × RTree) (fs : List (Bool × RTree)) (hf : f.1 = true) :
    leftNodes ws (f :: fs) = leftNodes ws fs := by
  simp [leftNodes, hf]

/-- The string of the node of the string of a contour, on a program extending the program of the node. -/
theorem pushAll_word_ext_sw {ws W : WordProgram} (hB : Backward ws) {l : List (ℕ × Bool)}
    (hl : ∀ x ∈ l, x.1 < ws.length) {P : ℕ} (hP : (pushAll ws l).1 = some P)
    (hW : ∃ more, W = (pushAll ws l).2 ++ more) : W.word P = itemsString W l := by
  obtain ⟨⟨m₁, e₁⟩, -, hacc, -, -⟩ := pushAll_spec hB l hl
  have hPl : P < (pushAll ws l).2.length := hacc P hP
  obtain ⟨m, rfl⟩ := hW
  rw [word_prefix _ _ _ hPl, pushAll_word_eq hB hl hP, e₁, List.append_assoc, itemsString_extend _ _ _ hl]

/-- **The near sides of a stretch read the string of its contour** (see the head of the file). -/
theorem sbStretchNear_words {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) :
    ∀ {ws : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws → StretchOK ws fs →
    (∃ more, s.program = (leftNodes ws fs).2 ++ more) → (∀ f ∈ fs, f.1 = true → f.2 ∈ s.rtrees) →
    (∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈ sbStretchCross fs ks (leftNodes ws fs).1 →
      RTree.crossing κ p true (.equality .nil) ∈ s.rtrees) →
    (sbStretchNear fs ks (leftNodes ws fs).1).flatMap s.itemWord = itemsString s.program (stretchContour fs)
  | _, [], _, _, _, _, _, _ => rfl
  | ws, f :: fs, ks, hB, h, hW, hR, hX => by
    have hcons : stretchContour (f :: fs) = f.2.contour ++ stretchContour fs := by simp [stretchContour]
    rw [hcons, itemsString_append_sl]
    by_cases hf : f.1 = true
    · rw [leftNodes_cons_right_sw ws f fs hf] at hW hX ⊢
      have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈ sbStretchCross fs ks (leftNodes ws fs).1 →
          RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
        simp only [sbStretchCross, hf, ↓reduceIte]; exact hm)
      have ih := sbStretchNear_words hnd fs ks hB h.tail hW (fun g hg => hR g (List.mem_cons_of_mem _ hg)) hX'
      simp only [sbStretchNear, hf, ↓reduceIte, List.flatMap_append]
      rw [ih, tree_itemWords_sw hnd (hR f List.mem_cons_self hf)]
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, -⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      rw [leftNodes_cons_left_sw ws f fs hf'] at hW hX ⊢
      have hWp : ∃ more, s.program = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      simp only [sbStretchNear, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      cases hP : (pushAll ws f.2.contour).1 with
      | none =>
        have hc := pushAll_none_iff ws _ hP
        have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
            sbStretchCross fs ks.tail (leftNodes (pushAll ws f.2.contour).2 fs).1 →
            RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hP]
          exact hm)
        rw [sbStretchNear_words hnd fs ks.tail hB₁ h₁ hW (fun g hg => hR g (List.mem_cons_of_mem _ hg)) hX', hc]
        rfl
      | some P =>
        have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
            sbStretchCross fs ks.tail (leftNodes (pushAll ws f.2.contour).2 fs).1 →
            RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hP]
          exact List.mem_cons_of_mem _ hm)
        have hT : RTree.crossing (ks.headD 0) P true (.equality .nil) ∈ s.rtrees := hX _ _ (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, hP]
          exact List.mem_cons_self)
        rw [List.flatMap_cons, sbStretchNear_words hnd fs ks.tail hB₁ h₁ hW
          (fun g hg => hR g (List.mem_cons_of_mem _ hg)) hX', itemWord_near_inv_sw hnd hT,
          pushAll_word_ext_sw hB hl hP hWp]

/-- **The far sides of the crossings of a stretch read the dual of the string of its trees of the left side** (see
the head of the file). -/
theorem sbStretchFar_words {s : Record} (hnd : (s.rtrees.flatMap RTree.keys).Nodup) :
    ∀ {ws : WordProgram} (fs : List (Bool × RTree)) (ks : List ℕ), Backward ws → StretchOK ws fs →
    (∃ more, s.program = (leftNodes ws fs).2 ++ more) →
    (∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈ sbStretchCross fs ks (leftNodes ws fs).1 →
      RTree.crossing κ p true (.equality .nil) ∈ s.rtrees) →
    (sbStretchFar fs ks (leftNodes ws fs).1).flatMap s.itemWord =
      itemsString s.program (dualList (stretchContour (fs.filter fun f => !f.1)))
  | _, [], _, _, _, _, _ => rfl
  | ws, f :: fs, ks, hB, h, hW, hX => by
    by_cases hf : f.1 = true
    · rw [leftNodes_cons_right_sw ws f fs hf] at hW hX ⊢
      have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈ sbStretchCross fs ks (leftNodes ws fs).1 →
          RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
        simp only [sbStretchCross, hf, ↓reduceIte]; exact hm)
      simp only [sbStretchFar, hf, ↓reduceIte, List.filter_cons, Bool.not_true, Bool.false_eq_true]
      exact sbStretchFar_words hnd fs ks hB h.tail hW hX'
    · have hf' : f.1 = false := by simpa using hf
      obtain ⟨hl, -⟩ := h f List.mem_cons_self
      obtain ⟨⟨m₁, e₁⟩, hB₁, -, -, -⟩ := pushAll_spec hB f.2.contour hl
      have h₁ : StretchOK (pushAll ws f.2.contour).2 fs := h.tail.mono (by rw [e₁]; simp)
      rw [leftNodes_cons_left_sw ws f fs hf'] at hW hX ⊢
      have hWp : ∃ more, s.program = (pushAll ws f.2.contour).2 ++ more := wordsExt_trans_us (leftNodes_ext hB₁ h₁) hW
      have hfil : ((f :: fs).filter fun f => !f.1) = f :: fs.filter fun f => !f.1 := by simp [hf']
      have hcons : stretchContour (f :: fs.filter fun f => !f.1) =
          f.2.contour ++ stretchContour (fs.filter fun f => !f.1) := by simp [stretchContour]
      rw [hfil, hcons, dualList_append_sw, itemsString_append_sl]
      simp only [sbStretchFar, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
      cases hP : (pushAll ws f.2.contour).1 with
      | none =>
        have hc := pushAll_none_iff ws _ hP
        have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
            sbStretchCross fs ks.tail (leftNodes (pushAll ws f.2.contour).2 fs).1 →
            RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hP]
          exact hm)
        rw [sbStretchFar_words hnd fs ks.tail hB₁ h₁ hW hX', hc]
        simp [dualList, itemsString]
      | some P =>
        have hX' : ∀ κ p, (0, RTree.crossing κ p true (.equality .nil)) ∈
            sbStretchCross fs ks.tail (leftNodes (pushAll ws f.2.contour).2 fs).1 →
            RTree.crossing κ p true (.equality .nil) ∈ s.rtrees := fun κ p hm => hX κ p (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, hP]
          exact List.mem_cons_of_mem _ hm)
        have hT : RTree.crossing (ks.headD 0) P true (.equality .nil) ∈ s.rtrees := hX _ _ (by
          simp only [sbStretchCross, hf', Bool.false_eq_true, ↓reduceIte, List.headD_cons, hP]
          exact List.mem_cons_self)
        rw [List.flatMap_append, sbStretchFar_words hnd fs ks.tail hB₁ h₁ hW hX', itemsString_dualList_sl]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [itemWord_far_inv_sw hnd hT, pushAll_word_ext_sw hB hl hP hWp, itemsString_dualList_sl]

end SymPlGH.Paper.Section14Record
