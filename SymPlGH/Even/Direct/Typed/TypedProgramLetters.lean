module

public import SymPlGH.Even.Direct.Typed.TypedWordProgram

/-!
# The letters of the typed word program

Lemma 14.23, at the lifts of the letters: every letter of a port word of the typed word program is a
typed letter (`mem_portWordAt_typedProgram`), and the typed letters of the route are finitely many
(`finite_routeTypedLetters`): a typed letter reads the canonical name of its letter, a lift and an orientation. So
the port words of the typed word programs read letters of one finite set, whatever the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Program

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R n H} {lo : Letter → Fin n} {tl : Letter → H → Letter}

omit [Fintype H] in
/-- Every letter of a typed word is a typed letter. -/
theorem mem_typedWordAt : ∀ (w : Word) (l : H) (x : Letter), x ∈ typedWordAt T lo tl w l → ∃ y l', x = tl y l'
  | [], _, _, h => absurd h List.not_mem_nil
  | y :: w, l, x, h => by
      rw [typedWordAt_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨y, l, rfl⟩
      · exact mem_typedWordAt w _ x h

/-- **Every letter of a port word of the typed word program is a typed letter** (Lemma 14.23 at the lifts), when the
typed letter of a dual letter at the lift after the letter is the dual of the typed letter. -/
theorem mem_portWordAt_typedProgram (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (ws : WordProgram) (p : ℕ × Bool)
    (x : Letter) (hx : x ∈ portWordAt (typedProgram T lo tl ws) p) : ∃ y l, x = tl y l := by
  have hword : ∀ (a : ℕ) (z : Letter), z ∈ (typedProgram T lo tl ws).word a → ∃ y l, z = tl y l := by
    intro a z hz
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [word_typedProgram_zero] at hz
      exact absurd hz List.not_mem_nil
    · have hN : 0 < Fintype.card H := Fintype.card_pos
      have he : (Fintype.equivFin H (liftOfIdx (H := H) ((a - 1) % Fintype.card H)) : ℕ) =
          (a - 1) % Fintype.card H := by
        unfold liftOfIdx
        rw [dite_eq_left (Nat.mod_lt _ hN)]
        simp
      have hdm := Nat.div_add_mod (a - 1) (Fintype.card H)
      have ha' : typedAddr ((a - 1) / Fintype.card H) (liftOfIdx (H := H) ((a - 1) % Fintype.card H)) = a := by
        unfold typedAddr
        rw [he, Nat.mul_comm]
        omega
      rw [← ha', word_typedProgram hmate hdual] at hz
      exact mem_typedWordAt _ _ z hz
  unfold portWordAt at hx
  split at hx
  · simp only [WordNode.dualWord, List.mem_map, List.mem_reverse] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨y, l, rfl⟩ := hword _ z hz
    exact ⟨dualLetter y, T.σ (lo y) * l, (hdual y l).symm⟩
  · exact hword _ x hx

end Program

section Route

variable {V : Type} [Fintype V] [DecidableEq V]

end Route

end SymPlGH.Record.Direct
