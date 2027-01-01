module

public import SymPlGH.Paper.Section14RecordMoveWBClearGrowDenotes
public import SymPlGH.Paper.Section14RecordMoveWBBare

/-!
# The node for the dual of the items read first (proof of Theorem 14.10, `Clearing`)

After the pass of a deleted corner the moved stretch has a node `w` of the program with its string (written by the
pass). The items read first in the relisted face are the moved stretch and then a few items more, given as pieces
`xs`; the node for the dual of their string (`frontDual`) is the dual of `w` when there are no more items, and
otherwise the string of the dual pieces of the further items (`writePieces`), then the dual of `w`, then their
concatenation. The program extends the old one, refers backwards, writes nonempty words of the listed letters, and
grows by at most two nodes for each further piece and two (`frontDual_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The node for the dual of the string of `w` followed by the pieces `xs`**, given the dual pieces `xs`:
the program with it, and the node. -/
def frontDual (ws : WordProgram) (w : ℕ) : List (ℕ × Bool) → WordProgram × ℕ
  | [] => (ws ++ [.dual w], ws.length)
  | x :: xs => ((writePieces ws (x :: xs)).1 ++ [.dual w, .cat (writePieces ws (x :: xs)).2
      (writePieces ws (x :: xs)).1.length], (writePieces ws (x :: xs)).1.length + 1)

theorem frontDual_spec {letters : List ℕ} {ws : WordProgram} (hB : Backward ws) {w : ℕ} (hw : w < ws.length)
    (hne : ∀ p < ws.length, ws.word p ≠ []) (hon : ProgOn letters ws) (xs : List (ℕ × Bool))
    (hxs : ∀ x ∈ xs, x.1 < ws.length) :
    (∃ more, (frontDual ws w xs).1 = ws ++ more) ∧ Backward (frontDual ws w xs).1 ∧
      (frontDual ws w xs).2 < (frontDual ws w xs).1.length ∧
      (frontDual ws w xs).1.word (frontDual ws w xs).2 = piecesWord ws xs ++ WordNode.dualWord (ws.word w) ∧
      (∀ p < (frontDual ws w xs).1.length, (frontDual ws w xs).1.word p ≠ []) ∧
      ProgOn letters (frontDual ws w xs).1 ∧
      (frontDual ws w xs).1.length ≤ ws.length + 2 * xs.length + 2 := by
  have hne₀ := noEmpty_of_words_nonempty hne
  cases xs with
  | nil =>
    have hB' : Backward (ws ++ [.dual w]) := backward_snoc_dual hB hw
    refine ⟨⟨_, rfl⟩, hB', by simp [frontDual], ?_, ?_, hon.snoc_dual hw, by simp [frontDual]⟩
    · simp only [frontDual]
      rw [word_snoc_read]; rfl
    · refine words_nonempty_of_noEmpty hB' (hne₀.append ?_)
      intro n hn; simp only [List.mem_singleton] at hn; subst hn; exact fun h => by cases h
  | cons x xs =>
    obtain ⟨⟨m₁, hm₁⟩, hB₁, hY, hYw, hl₁⟩ := writePieces_spec hB (x :: xs) (List.cons_ne_nil _ _) hxs
    set W := writePieces ws (x :: xs) with hW
    have hw₁ : w < W.1.length := by rw [hm₁, List.length_append]; omega
    have hB₂ : Backward (W.1 ++ [.dual w]) := backward_snoc_dual hB₁ hw₁
    have hB₃ : Backward ((W.1 ++ [.dual w]) ++ [.cat W.2 W.1.length]) :=
      backward_snoc_cat hB₂ (by simp; omega) (by simp)
    have e : W.1 ++ [.dual w, .cat W.2 W.1.length] = (W.1 ++ [.dual w]) ++ [.cat W.2 W.1.length] := by simp
    have hfd : frontDual ws w (x :: xs) = (W.1 ++ [.dual w, .cat W.2 W.1.length], W.1.length + 1) := rfl
    rw [hfd, e]
    obtain ⟨more, hmore, hne₁⟩ := writePieces_noEmpty ws (x :: xs) (List.cons_ne_nil _ _)
    have hon₁ : ProgOn letters W.1 := hon.ofPieces _ (List.cons_ne_nil _ _) hxs
    refine ⟨⟨m₁ ++ [WordNode.dual w, WordNode.cat W.2 W.1.length], by rw [hm₁]; simp⟩, hB₃, by simp, ?_, ?_,
      (hon₁.snoc_dual hw₁).snoc_cat (by simp; omega) (by simp), ?_⟩
    · rw [show W.1.length + 1 = (W.1 ++ [(WordNode.dual w : WordNode ℕ ℕ)]).length by simp, word_snoc_read]
      simp only [WordNode.read]
      rw [WordProgram.word_append _ _ hY, hYw, word_snoc_read]
      simp only [WordNode.read]
      rw [hm₁, WordProgram.word_append _ _ hw]
    · refine words_nonempty_of_noEmpty hB₃ ?_
      show NoEmpty ((W.1 ++ [WordNode.dual w]) ++ [WordNode.cat W.2 W.1.length])
      refine ((?_ : NoEmpty W.1).append ?_).append ?_
      · rw [hmore]; exact hne₀.append hne₁
      · intro n hn; simp only [List.mem_singleton] at hn; subst hn; exact fun h => by cases h
      · intro n hn; simp only [List.mem_singleton] at hn; subst hn; exact fun h => by cases h
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have := hl₁
      have hd : dualCount (x :: xs) ≤ (x :: xs).length := by
        unfold dualCount; exact List.length_filter_le _ _
      simp only [List.length_cons] at this hd
      omega

theorem foldl_writePiece_length_le : ∀ (ps : List (ℕ × Bool)) (st : WordProgram × ℕ),
    (ps.foldl writePiece st).1.length ≤ st.1.length + 2 * ps.length
  | [], st => by simp
  | x :: ps, st => by
    have h := foldl_writePiece_length_le ps (writePiece st x)
    have h' : (writePiece st x).1.length ≤ st.1.length + 2 := by
      unfold writePiece; split <;> simp
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- The program with the node for the dual string grows by at most two nodes for each piece and two. -/
theorem frontDual_length_le (ws : WordProgram) (w : ℕ) (xs : List (ℕ × Bool)) :
    (frontDual ws w xs).1.length ≤ ws.length + 2 * xs.length + 2 := by
  cases xs with
  | nil => simp [frontDual]
  | cons x xs =>
    have h := foldl_writePiece_length_le xs (firstPiece ws x)
    have h' : (firstPiece ws x).1.length ≤ ws.length + 1 := by
      unfold firstPiece; split <;> simp
    simp only [frontDual, writePieces, List.length_append, List.length_cons, List.length_nil]
    omega

end SymPlGH.Paper.Section14Record
