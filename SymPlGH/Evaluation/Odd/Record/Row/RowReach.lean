module

public import SymPlGH.Evaluation.Odd.Record.Row.RowShared

/-!
# The reached columns are closed under the selected words of line letters

Lemma 12.9 (in its proof every requested column stays in `C_0`, and a change of column at a tensor runs through
an old word), Lemma 12.7, read in the labelled frame of Lemma 13.27.

* `exists_selectedAt`: every selected word is the selection of its letters at some reader slots;
* `LiftedLetters.Reached.append`: **a block carried by a selected word of line letters from a reached block is
  reached**, by the concatenation of the two words (`MoritaLines.leftOf_append`, `LiftedLetters.word_append`);
* `LiftedLetters.Reached.step`: the same for one typed line letter read at its left lift.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **Every selected word is the selection of its letters at some reader slots.** -/
theorem exists_selectedAt : ∀ (w : List (Fin R.letters)) (sw : SelWord R), sw.map Sigma.fst = w →
    ∃ pos : (i : Fin w.length) → Fin (R.readerCount (w.get i)), selectedAt w pos = sw
  | [], [], _ => ⟨fun i => i.elim0, rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: w, ⟨b, i⟩ :: sw, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h'⟩ := h
      obtain ⟨pos, hpos⟩ := exists_selectedAt w sw h'
      refine ⟨Fin.cons (α := fun j => Fin (R.readerCount ((b :: w).get j))) i pos, ?_⟩
      unfold selectedAt
      rw [List.ofFn_succ, ← hpos]
      rfl

namespace LiftedLetters

variable {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {M : MoritaLines R laws}

/-- **A block carried by a selected word of line letters from a reached block is reached** (a move of the columns in
the proof of Lemma 12.9): the word read at the lift of the reached block, followed by the word reaching that block. -/
theorem Reached.append {l : H} {c c₁ : Fin M.blocks} (hc : T.Reached M l c) (W : List (Fin n))
    (posW : (i : Fin (T.word W (leftLift T.σ W l)).length) → Fin (R.readerCount ((T.word W (leftLift T.σ W l)).get i)))
    (hW : ∀ x ∈ T.word W (leftLift T.σ W l), M.isLine x)
    (hc₁ : M.leftOf (selectedAt (T.word W (leftLift T.σ W l)) posW) c = some c₁) :
    T.Reached M (leftLift T.σ W l) c₁ := by
  obtain ⟨U, posU, rfl, hU, hUc⟩ := hc
  have hlift : leftLift T.σ (W ++ U) 1 = leftLift T.σ W (leftLift T.σ U 1) := leftLift_append T.σ W U 1
  have hword : T.word (W ++ U) (leftLift T.σ (W ++ U) 1) =
      T.word W (leftLift T.σ W (leftLift T.σ U 1)) ++ T.word U (leftLift T.σ U 1) := by
    rw [hlift, T.word_append, wordPerm_mul_leftLift]
  have hmap : (selectedAt (T.word W (leftLift T.σ W (leftLift T.σ U 1))) posW ++
      selectedAt (T.word U (leftLift T.σ U 1)) posU).map Sigma.fst =
        T.word (W ++ U) (leftLift T.σ (W ++ U) 1) := by
    rw [hword, List.map_append]
    unfold selectedAt
    simp only [List.map_ofFn]
    congr 1 <;> exact List.ofFn_get _
  obtain ⟨pos, hpos⟩ := exists_selectedAt _ _ hmap
  refine ⟨W ++ U, pos, hlift, fun x hx => ?_, ?_⟩
  · rw [hword, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hW x hx
    · exact hU x hx
  · rw [hpos, MoritaLines.leftOf_append, hUc]
    exact hc₁

/-- **A block carried by a typed line letter from a reached block is reached** (one step;
Lemma 13.27 and Theorem 13.30): the letter `a` read at its left lift `l`, from a block reached at
its right lift `σ_a l`. -/
theorem Reached.step {l : H} {c d : Fin M.blocks} (a : Fin n) (i : Fin (R.readerCount (T.lo l a)))
    (hx : M.isLine (T.lo l a)) (hc : T.Reached M (T.σ a * l) c) (hcd : M.leftOf [⟨T.lo l a, i⟩] c = some d) :
    T.Reached M l d := by
  obtain ⟨U, posU, hl, hU, hUc⟩ := hc
  have hlift : leftLift T.σ (a :: U) 1 = l := by
    have e := leftLift_append T.σ [a] U 1
    simp only [List.singleton_append] at e
    rw [e, hl]
    simp [leftLift]
  have hword : T.word (a :: U) (leftLift T.σ (a :: U) 1) = T.lo l a :: T.word U (leftLift T.σ U 1) := by
    rw [hlift, hl]
    rfl
  have hmap : ((⟨T.lo l a, i⟩ : Σ x : Fin R.letters, Fin (R.readerCount x)) ::
      selectedAt (T.word U (leftLift T.σ U 1)) posU).map Sigma.fst =
        T.word (a :: U) (leftLift T.σ (a :: U) 1) := by
    rw [hword, List.map_cons]
    unfold selectedAt
    simp only [List.map_ofFn]
    congr 1
    exact List.ofFn_get _
  obtain ⟨pos, hpos⟩ := exists_selectedAt _ _ hmap
  refine ⟨a :: U, pos, hlift, fun x hx' => ?_, ?_⟩
  · rw [hword, List.mem_cons] at hx'
    rcases hx' with rfl | hx'
    · exact hx
    · exact hU x hx'
  · rw [hpos, ← List.singleton_append, MoritaLines.leftOf_append, hUc]
    exact hcd

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
