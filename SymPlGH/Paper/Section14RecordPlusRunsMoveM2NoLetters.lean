module

public import SymPlGH.Paper.Section14RecordMoveM2InvProgram
public import SymPlGH.Paper.Section14RecordMoveM2Op

/-!
# The contraction writes no letter (Lemma 14.8, Lemma 14.40, the leaves of the program)

The nodes that the contraction appends to the program, for the string of the pieces (`writePieces`) and for the
normal form of the merged tree (`RTree.norm`), are concatenations, duals and the empty node, never letters
(`m2Nf_appendsNoLetter`). So every letter node of the program after the contraction is an old node
(`m2Nf_letter_old`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **`ws'` is `ws` with nodes appended that are no letters.** -/
def AppendsNoLetter (ws ws' : WordProgram) : Prop :=
  (∃ more, ws' = ws ++ more) ∧ ∀ i, ws.length ≤ i → ∀ c o, ws'.getD i .empty ≠ .letter c o

theorem AppendsNoLetter.refl (ws : WordProgram) : AppendsNoLetter ws ws :=
  ⟨⟨[], by simp⟩, fun i hi c o => by rw [List.getD_eq_default _ _ hi]; simp⟩

theorem AppendsNoLetter.trans {a b c : WordProgram} (h₁ : AppendsNoLetter a b) (h₂ : AppendsNoLetter b c) :
    AppendsNoLetter a c := by
  obtain ⟨⟨m₁, rfl⟩, n₁⟩ := h₁
  obtain ⟨⟨m₂, rfl⟩, n₂⟩ := h₂
  refine ⟨⟨m₁ ++ m₂, by simp⟩, fun i hi x o => ?_⟩
  by_cases hb : i < (a ++ m₁).length
  · rw [List.getD_append _ _ _ _ hb]; exact n₁ i hi x o
  · exact n₂ i (by omega) x o

theorem AppendsNoLetter.of_list (ws l : WordProgram) (hl : ∀ n ∈ l, ∀ c o, n ≠ .letter c o) :
    AppendsNoLetter ws (ws ++ l) := by
  refine ⟨⟨l, rfl⟩, fun i hi c o h => ?_⟩
  by_cases hil : i < (ws ++ l).length
  · rw [List.getD_eq_getElem _ _ hil, List.getElem_append_right (by omega)] at h
    exact hl _ (List.getElem_mem _) c o h
  · rw [List.getD_eq_default _ _ (by omega)] at h; cases h

theorem appendsNoLetter_mergeNodes (ws : WordProgram) (p₁ : ℕ) (inv₁ : Bool) (p₂ : ℕ) (inv₂ : Bool) :
    AppendsNoLetter ws (mergeNodes ws p₁ inv₁ p₂ inv₂).2.2 := by
  unfold mergeNodes
  split_ifs
  · exact AppendsNoLetter.of_list _ _ (by simp [mergeNode]; split <;> simp)
  · exact AppendsNoLetter.of_list _ _ (by simp)
  · exact AppendsNoLetter.of_list _ _ (by simp)

theorem appendsNoLetter_crossOn (key p : ℕ) (inv : Bool) (c : RTree) (s : WordProgram × ℕ) :
    AppendsNoLetter s.1 (RTree.crossOn key p inv c s).2.1.1 := by
  match c with
  | .equality .nil => exact AppendsNoLetter.refl _
  | .crossing k₂ p₂ inv₂ c₂ => simpa [RTree.crossOn] using appendsNoLetter_mergeNodes s.1 p inv p₂ inv₂
  | .readout kr k z d =>
    show AppendsNoLetter s.1 (s.1 ++ absorbNodes s.1 p z inv)
    exact AppendsNoLetter.of_list _ _ (by unfold absorbNodes; split <;> simp)
  | .equality (.cons t rest) => exact AppendsNoLetter.refl _
  | .corner c => exact AppendsNoLetter.refl _

mutual
theorem appendsNoLetter_norm : ∀ (t : RTree) (s : WordProgram × ℕ), AppendsNoLetter s.1 (t.norm s).2.1.1
  | .equality cs, s => by simpa [RTree.norm] using appendsNoLetter_normF cs s
  | .crossing key p inv c, s => by
    simp only [RTree.norm]
    exact (appendsNoLetter_norm c s).trans (appendsNoLetter_crossOn key p inv _ _)
  | .readout _ _ _ _, s => by simpa [RTree.norm] using AppendsNoLetter.refl s.1
  | .corner _, s => by simpa [RTree.norm] using AppendsNoLetter.refl s.1

theorem appendsNoLetter_normF : ∀ (cs : RForest) (s : WordProgram × ℕ), AppendsNoLetter s.1 (cs.norm s).2.1.1
  | .nil, s => by simpa [RForest.norm] using AppendsNoLetter.refl s.1
  | .cons t rest, s => by
    simp only [RForest.norm]
    exact (appendsNoLetter_norm t s).trans (appendsNoLetter_normF rest _)
end

theorem appendsNoLetter_foldl : ∀ (ps : List (ℕ × Bool)) (s : WordProgram × ℕ),
    AppendsNoLetter s.1 (ps.foldl writePiece s).1
  | [], s => AppendsNoLetter.refl _
  | x :: ps, s => by
    rw [List.foldl_cons]
    refine AppendsNoLetter.trans ?_ (appendsNoLetter_foldl ps _)
    unfold writePiece
    split_ifs
    · exact AppendsNoLetter.of_list _ _ (by simp)
    · exact AppendsNoLetter.of_list _ _ (by simp)

theorem appendsNoLetter_writePieces (ws : WordProgram) (ps : List (ℕ × Bool)) :
    AppendsNoLetter ws (writePieces ws ps).1 := by
  match ps with
  | [] => exact AppendsNoLetter.of_list _ _ (by simp)
  | x :: ps =>
    show AppendsNoLetter ws (ps.foldl writePiece (firstPiece ws x)).1
    refine AppendsNoLetter.trans ?_ (appendsNoLetter_foldl ps _)
    unfold firstPiece
    split_ifs
    · exact AppendsNoLetter.of_list _ _ (by simp)
    · exact AppendsNoLetter.refl _

/-- **The contraction appends no letter to the program.** -/
theorem m2Nf_appendsNoLetter (r : Record) (d : ℕ) : AppendsNoLetter r.program (r.m2Nf d).2.1.1 := by
  have h₁ : AppendsNoLetter r.program (r.m2Wy d).1 := by
    unfold Record.m2Wy m2Write
    split_ifs
    · exact AppendsNoLetter.refl _
    · exact appendsNoLetter_writePieces _ _
  unfold Record.m2Nf
  exact h₁.trans (appendsNoLetter_norm _ _)

/-- **A letter of the program after the contraction is an old node.** -/
theorem m2Nf_letter_old (r : Record) (d : ℕ) {q : ℕ} (h : ∃ c o, (r.m2Nf d).2.1.1.getD q .empty = .letter c o) :
    q < r.program.length := by
  by_contra hq
  obtain ⟨c, o, hc⟩ := h
  exact (m2Nf_appendsNoLetter r d).2 q (by omega) c o hc

end SymPlGH.Paper.Section14Record
