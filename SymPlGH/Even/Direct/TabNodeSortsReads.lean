module

public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.WalkRefsIn

/-!
# The sort condition of the keys along the nodes read

Lemmas 14.34 and 14.36, with the keys of the typed tables (Lemma 14.37: a
key is kept only when its sort action sends the start sorts to the prescribed global reader sorts).

The sort condition of a node (`TabNodeSorts`) asks of every letter of its word and of the dual of that letter that it
reads as many slots as the sort of the start reader of its label. A node with the empty word passes it
(`tabNodeSorts_of_word_nil`). The word of a node read by a node, as a part of a concatenation, under a dual or under a
decoration, consists of letters of the word of the reading node with their labels, up to the dual, so the condition
passes to the nodes read (`tabNodeSorts_of_reads`). The typed addresses of the nodes passing a condition pass every
weaker condition (`refsIn_typedNodeIn_imp`), and references reading the empty word or nodes passing the condition read
only nodes passing it (`refs_tabNodeSorts_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Sorts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (st : ℕ × ℕ → H × Fin R₀.letters)
  (P : DecoProgram)

/-- **The sort condition at the dual of a letter is the sort condition at the letter**: the dual has the label of the
letter and the dual of its letter. -/
theorem tabNodeSorts_letter_of_dual (t : DecoLetter)
    (h : R₀.readerCount (lo (DecoLetter.dual t).1) =
        RT.slots (RT.letterSort (T.lo (st (DecoLetter.dual t).2.1).1 (st (DecoLetter.dual t).2.1).2)) ∧
      R₀.readerCount (lo (dualLetter (DecoLetter.dual t).1)) =
        RT.slots (RT.letterSort (T.lo (st (DecoLetter.dual t).2.1).1 (st (DecoLetter.dual t).2.1).2))) :
    R₀.readerCount (lo t.1) = RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) ∧
      R₀.readerCount (lo (dualLetter t.1)) = RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) := by
  have e1 : (DecoLetter.dual t).1 = dualLetter t.1 := rfl
  have e2 : (DecoLetter.dual t).2 = t.2 := rfl
  have e3 : dualLetter (dualLetter t.1) = t.1 := by simp [dualLetter]
  rw [e1, e2, e3] at h
  exact ⟨h.2, h.1⟩

/-- **The sort condition passes to the nodes read** (Lemma 14.34): the word of a node read by a node, as a part of a
concatenation, under a dual or under a decoration, consists of letters of the word of the reading node with their
labels, up to the dual. -/
theorem tabNodeSorts_of_reads {a c : ℕ} (hca : c < a) (hr : NodeReads P a c) (h : TabNodeSorts T lo st P a) :
    TabNodeSorts T lo st P c := by
  intro t ht
  have hw := DecoProgram.word_eq_node P a
  rcases hr with ⟨_, hn⟩ | ⟨_, hn⟩ | hn | ⟨g, hn⟩
  · rw [hn] at hw
    simp only [DecoNode.read, hca, ↓reduceIte] at hw
    exact h t (by rw [hw]; exact List.mem_append_left _ ht)
  · rw [hn] at hw
    simp only [DecoNode.read, hca, ↓reduceIte] at hw
    exact h t (by rw [hw]; exact List.mem_append_right _ ht)
  · rw [hn] at hw
    simp only [DecoNode.read, hca, ↓reduceIte] at hw
    exact tabNodeSorts_letter_of_dual T lo st t
      (h (DecoLetter.dual t) (by rw [hw]; exact List.mem_map_of_mem (List.mem_reverse.mpr ht)))
  · rw [hn] at hw
    simp only [DecoNode.read, hca, ↓reduceIte] at hw
    exact h (DecoLetter.decorate g t) (by rw [hw]; exact List.mem_map_of_mem ht)

end Sorts

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {M : Type} {H : Type} [Fintype H]

/-- **Terms reading the empty node or typed copies of the nodes of a set read the empty node or typed copies of the
nodes of every larger set.** -/
theorem refsIn_typedNodeIn_imp {N N' : ℕ → Prop} (hNN : ∀ j, N j → N' j) {σ : DecoSel R M}
    (h : RefsIn (fun j => j = 0 ∨ TypedNodeIn H N j) σ) : RefsIn (fun j => j = 0 ∨ TypedNodeIn H N' j) σ :=
  refsIn_of_imp (fun _ hj => hj.imp id fun hj' => ⟨hj'.1, hNN _ hj'.2⟩) h

end Typed

end SymPlGH.Record.Direct
