module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsSectors

/-!
# The legs of the sector vector by position

Lemma 17.27 (type Q: the corner twist of the `A` legs).

The leg of an occurrence of a letter at a position of a word is the number of its occurrences before the position, and
the occurrence of that number sits at the position (`occPos_count_take`). So the sector vector of the `A` legs of a
pair of tuples, read at the leg of an `A` position, is the sector of the letter at that position (`epsOfA_count_take`;
at an output position the leg is the number of `A` before it in the output, `epsOfA_out`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Ribbon Strand

section Occ

variable {α : Type} [DecidableEq α] (a : α)

/-- An occurrence at position `p` is counted after the prefix of length `p`. -/
theorem count_take_lt : ∀ (w : List α) (p : ℕ) (hp : p < w.length), w[p] = a → (w.take p).count a < w.count a
  | [], _, hp, _ => absurd hp (by simp)
  | b :: w, 0, _, h => by simp_all
  | b :: w, p + 1, hp, h => by
    have := count_take_lt w p (by simpa using hp) (by simpa using h)
    simp only [List.take_succ_cons, List.count_cons]
    omega

/-- **The occurrence of the number of occurrences before a position of the letter sits at that position.** -/
theorem occPos_count_take : ∀ (w : List α) (p : ℕ) (hp : p < w.length) (h : w[p] = a),
    (occPos a w ⟨(w.take p).count a, count_take_lt a w p hp h⟩ : ℕ) = p
  | [], _, hp, _ => absurd hp (by simp)
  | b :: w, 0, _, h => by
    have hb : b = a := by simpa using h
    unfold occPos
    simp [hb]
  | b :: w, p + 1, hp, h => by
    have ih := occPos_count_take w p (by simpa using hp) (by simpa using h)
    unfold occPos
    by_cases hb : b = a
    · have hk : ((b :: w).take (p + 1)).count a ≠ 0 := by simp [hb]
      rw [dite_eq_left hb, dite_eq_right hk]
      simp only [Fin.val_succ]
      have e : (⟨((b :: w).take (p + 1)).count a - 1, by
          have := count_take_lt a (b :: w) (p + 1) hp h; simp [hb] at this ⊢; omega⟩ : Fin (w.count a)) =
          ⟨(w.take p).count a, count_take_lt a w p (by simpa using hp) (by simpa using h)⟩ := by
        ext
        simp [hb]
      rw [e, ih]
    · rw [dite_eq_right hb]
      simp only [Fin.val_succ]
      have e : (⟨((b :: w).take (p + 1)).count a, by
          have := count_take_lt a (b :: w) (p + 1) hp h; simpa [hb] using this⟩ : Fin (w.count a)) =
          ⟨(w.take p).count a, count_take_lt a w p (by simpa using hp) (by simpa using h)⟩ := by
        ext
        simp [hb]
      rw [e, ih]

end Occ

section Keys

variable {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2) (xa : Fin n) {u v : List (Fin n)}

/-- **The sector vector at the leg of an `A` position is the sector of the letter at that position.** -/
theorem epsOfA_count_take (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) (p : ℕ) (hp : p < (v ++ u).length)
    (h : (v ++ u)[p] = xa) :
    epsOfA sec xa j i ⟨((v ++ u).take p).count xa, count_take_lt xa (v ++ u) p hp h⟩ =
      (keysW sec v j ++ keysW sec u i).getD p 0 := by
  show (keysW sec v j ++ keysW sec u i).getD (occPos xa (v ++ u) _) 0 = _
  rw [occPos_count_take xa (v ++ u) p hp h]

/-- **The sector vector at the leg of an `A` output position**, the number of `A` before it in the output, is the
sector of the output letter at that position. -/
theorem epsOfA_out (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) (p : ℕ) (hp : p < v.length) (h : v[p] = xa)
    (hk : (v.take p).count xa < (v ++ u).count xa) :
    epsOfA sec xa j i ⟨(v.take p).count xa, hk⟩ = (keysW sec v j).getD p 0 := by
  have hp' : p < (v ++ u).length := by simp only [List.length_append]; omega
  have h' : (v ++ u)[p] = xa := by rw [List.getElem_append_left hp]; exact h
  have e : (⟨(v.take p).count xa, hk⟩ : Fin ((v ++ u).count xa)) =
      ⟨((v ++ u).take p).count xa, count_take_lt xa (v ++ u) p hp' h'⟩ := by
    ext
    simp [List.take_append_of_le_length (Nat.le_of_lt hp)]
  rw [e, epsOfA_count_take sec xa j i p hp' h', List.getD_append _ _ _ _ (by rw [length_keysW]; exact hp)]

end Keys

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
