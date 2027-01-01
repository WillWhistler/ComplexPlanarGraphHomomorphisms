module

public import SymPlGH.Even.Direct.Cut.CutVirtProgram

/-!
# The orientation of the copy of a letter

Lemmas 14.34 and 14.37 (no word is expanded). The descent to the copy of a letter of a
recipe word (`occStep`) stops at the letter node of the word program the letter reads; the copy reads the letter
forward exactly when the letter of the word has the orientation of that node (`occStep_leaf`), so the orientation of
the copy is read off the letter of the word and its node, without writing any copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CutGraph

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct

/-- **The descent stops at the letter node of the letter, and the copy reads it forward exactly when the letter has the
orientation of the node.** -/
theorem occStep_leaf (ws : WordProgram) (a : ℕ) :
    ∀ (j b : ℕ) (h : j < (copyOccs ws a b).length) (n : ℕ), a < n →
      ∃ x d, ws.getD ((occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[n] (a, j, b)).1 .empty = .letter x d ∧
        ((copyOccs ws a b)[j]'h).2 = (((ws.word a).getD j (0, false)).2 == d) := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro j b h n hn
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have hlen : ∀ c b', (CoreProg.wordLens ws).getD c 0 = (copyOccs ws c b').length := fun c b' => by
    rw [length_copyOccs, CoreProg.word_length]
  have hc := copyOccs_eq ws a b
  have hw := word_eq_read_getD ws a
  cases hnode : ws.getD a .empty with
  | empty =>
      rw [hnode] at hc
      dsimp only at hc
      have h0 := h
      rw [hc] at h0
      exact absurd h0 (Nat.not_lt_zero _)
  | letter x d =>
      rw [hnode] at hc hw
      dsimp only at hc
      have h1 : j < [((b, true) : ℕ × Bool)].length := by rw [← hc]; exact h
      have hj : j = 0 := by simpa using h1
      subst hj
      have hfix : ∀ m, (occStep ws (CoreProg.wordLens ws) (treeSizes ws))^[m] (a, 0, b) = (a, 0, b) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
            rw [Function.iterate_succ_apply]
            have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, 0, b) = (a, 0, b) := by
              simp only [occStep, occNext, hnode]
            rw [hs]
            exact ihm
      have hs0 : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, 0, b) = (a, 0, b) := by
        simp only [occStep, occNext, hnode]
      refine ⟨x, d, ?_, ?_⟩
      · rw [hs0, hfix]
        exact hnode
      · have e : ((copyOccs ws a b)[0]'h).2 = true := by
          have := congrArg (fun L => L.getD 0 (0, false)) hc
          simp only [List.getD_eq_getElem _ _ h, List.getD_cons_zero] at this
          rw [this]
        rw [e, hw]
        simp [WordNode.read]
  | cat l r =>
      rw [hnode] at hc hw
      dsimp only at hc
      simp only [WordNode.read] at hw
      by_cases hl : l < a
      · by_cases hjl : j < (CoreProg.wordLens ws).getD l 0
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (l, j, b) := by
            simp only [occStep, occNext, hnode, hl, hjl, and_self, ↓reduceIte]
          rw [hs]
          have hjl' : j < (copyOccs ws l b).length := by rw [← hlen]; exact hjl
          simp only [hl, ↓reduceIte] at hc hw
          obtain ⟨x, d, hx, hd⟩ := ih l hl j b hjl' n (by omega)
          refine ⟨x, d, hx, ?_⟩
          have h2 : j < (copyOccs ws l b ++ if r < a then copyOccs ws r (b + treeSize ws l) else []).length := by
            rw [← hc]; exact h
          have hwl : j < (ws.word l).length := by rw [CoreProg.word_length]; exact hjl
          have e : ((copyOccs ws a b)[j]'h).2 = ((copyOccs ws l b)[j]'hjl').2 := by
            have := congrArg (fun L => L.getD j (0, false)) hc
            simp only [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h2,
              List.getElem_append_left hjl'] at this
            rw [this]
          rw [e, hd, hw, List.getD_append _ _ _ _ hwl]
        · by_cases hr : r < a
          · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
                (r, j - (CoreProg.wordLens ws).getD l 0, b + (treeSizes ws).getD l 1) := by
              simp only [occStep, occNext, hnode, hl, hjl, hr, and_false, ↓reduceIte]
            rw [hs, getD_treeSizes]
            simp only [hl, hr, ↓reduceIte] at hc hw
            have h2 : j < (copyOccs ws l b ++ copyOccs ws r (b + treeSize ws l)).length := by rw [← hc]; exact h
            have hA : (copyOccs ws l b).length = (CoreProg.wordLens ws).getD l 0 := (hlen l b).symm
            have hjA : (copyOccs ws l b).length ≤ j := by omega
            have h' : j - (CoreProg.wordLens ws).getD l 0 < (copyOccs ws r (b + treeSize ws l)).length := by
              rw [List.length_append] at h2
              omega
            obtain ⟨x, d, hx, hd⟩ := ih r hr _ _ h' n (by omega)
            refine ⟨x, d, hx, ?_⟩
            have e : ((copyOccs ws a b)[j]'h).2 =
                ((copyOccs ws r (b + treeSize ws l))[j - (CoreProg.wordLens ws).getD l 0]'h').2 := by
              have := congrArg (fun L => L.getD j (0, false)) hc
              simp only [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h2,
                List.getElem_append_right hjA, hA] at this
              rw [this]
            have hwl : (ws.word l).length ≤ j := by rw [CoreProg.word_length]; omega
            rw [e, hd, hw, List.getD_append_right _ _ _ _ hwl, CoreProg.word_length]
          · simp only [hl, hr, ↓reduceIte, List.append_nil] at hc
            have h2 : j < (copyOccs ws l b).length := by rw [← hc]; exact h
            rw [← hlen] at h2
            exact absurd h2 hjl
      · by_cases hr : r < a
        · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) = (r, j, b) := by
            simp only [occStep, occNext, hnode, hl, hr, false_and, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
          rw [hs]
          simp only [hl, hr, ↓reduceIte, List.nil_append] at hc hw
          have h2 : j < (copyOccs ws r b).length := by rw [← hc]; exact h
          obtain ⟨x, d, hx, hd⟩ := ih r hr j b h2 n (by omega)
          refine ⟨x, d, hx, ?_⟩
          have e : ((copyOccs ws a b)[j]'h).2 = ((copyOccs ws r b)[j]'h2).2 := by
            have := congrArg (fun L => L.getD j (0, false)) hc
            simp only [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h2] at this
            rw [this]
          rw [e, hd, hw]
        · simp only [hl, hr, ↓reduceIte, List.append_nil] at hc
          have h0 := h
          rw [hc] at h0
          exact absurd h0 (Nat.not_lt_zero _)
  | dual x =>
      rw [hnode] at hc hw
      dsimp only at hc
      simp only [WordNode.read] at hw
      by_cases hx : x < a
      · have hs : occStep ws (CoreProg.wordLens ws) (treeSizes ws) (a, j, b) =
            (x, (CoreProg.wordLens ws).getD x 0 - 1 - j, b) := by
          simp only [occStep, occNext, hnode, hx, ↓reduceIte]
        rw [hs, hlen x b]
        simp only [hx, ↓reduceIte] at hc hw
        have h2 : j < ((copyOccs ws x b).reverse.map fun z => (z.1, !z.2)).length := by rw [← hc]; exact h
        have hjx : j < (copyOccs ws x b).length := by simpa using h2
        have h' : (copyOccs ws x b).length - 1 - j < (copyOccs ws x b).length := by omega
        obtain ⟨y, d, hy, hd⟩ := ih x hx _ b h' n (by omega)
        refine ⟨y, d, hy, ?_⟩
        have e : ((copyOccs ws a b)[j]'h).2 = !((copyOccs ws x b)[(copyOccs ws x b).length - 1 - j]'h').2 := by
          have := congrArg (fun L => L.getD j (0, false)) hc
          simp only [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h2, List.getElem_map,
            List.getElem_reverse] at this
          rw [this]
        have hlw : (copyOccs ws x b).length = (ws.word x).length := by rw [length_copyOccs]
        rw [e, hd, hw]
        unfold WordNode.dualWord
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_reverse (by omega), hlw]
        cases hX : (ws.word x)[(ws.word x).length - 1 - j]? with
        | none => exact absurd hX (by simp; omega)
        | some X =>
            obtain ⟨xa, xb⟩ := X
            cases xb <;> cases d <;> rfl
      · simp only [hx, ↓reduceIte] at hc
        have h0 := h
        rw [hc] at h0
        exact absurd h0 (Nat.not_lt_zero _)

end SymPlGH.Record.Direct.CutGraph
