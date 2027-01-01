module

public import SymPlGH.Even.Direct.EnvBaseStarts
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.Typed.TypedWordTabs
public import SymPlGH.Even.Direct.Route.RouteTypedOracle

/-!
# The turn tuple of the typed oracle at another start field

Lemmas 14.23 and 14.37, at the typed datum (Lemmas 13.25 and 14.37). A term over a decorated
word program reads the start field of its reading only at the labels and letters of the letters of the words of the
program and of their duals (`den_start_congr`); so does the turn tuple read from an oracle (`oracleTurns_start_congr`).
Every letter of a word of the typed decorated program is a letter of a word of the program typed at a lift, with its
label (`mem_word_typedDecoProgram`). So the turn tuple of the typed oracle is the same at two readings of the
decorations whose starts agree at the labels and letters of the words of the program, both starting dual letters
alike (`oracleTurns_tdReading_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Den

variable {R : RecordDatum L} (P : DecoProgram) (D : DecoReading R)
  (st : ℕ × ℕ → (a : Fin R.letters) → Fin (R.readerCount a))

/-- **A term reads the start field only at the labels and letters of the words of the program and of their duals.** -/
theorem den_start_congr
    (h : ∀ j, ∀ t ∈ P.word j, st t.2.1 (D.lo t.1) = D.start t.2.1 (D.lo t.1) ∧
      st t.2.1 (D.lo (DecoLetter.dual t).1) = D.start t.2.1 (D.lo (DecoLetter.dual t).1)) :
    ∀ σ : DecoSel R R.Perms, DecoSel.den P ({ D with start := st } : DecoReading R) σ = DecoSel.den P D σ := by
  have hw : ∀ (i : ℕ) (b : Bool) (g : R.Perms),
      (decoWordAt P i b).map (({ D with start := st } : DecoReading R).selOf g) =
        (decoWordAt P i b).map (D.selOf g) := by
    intro i b g
    refine List.map_congr_left fun t ht => EvenProg.selOf_start_congr D st g t ?_
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact (h i u hu).2
    · simp only [decoWordAt, ↓reduceIte] at ht
      exact (h i t ht).1
  intro σ
  induction σ with
  | lit _ => rfl
  | ref i g b => exact hw i b g
  | cat x y hx hy =>
      show DecoSel.den P _ x ++ DecoSel.den P _ y = DecoSel.den P D x ++ DecoSel.den P D y
      rw [hx, hy]
  | dupRef s i g b =>
      show DecoSel.dupPairs s _ = DecoSel.dupPairs s _
      rw [hw i b g]

variable {d : ℕ} (hr : ∀ a, R.readerCount a ≤ d) {n : ℕ} {S : CouponSignature n}

/-- **The turn tuple read from an oracle reads the start field only at the labels and letters of the words of the
program and of their duals.** -/
theorem oracleTurns_start_congr
    (h : ∀ j, ∀ t ∈ P.word j, st t.2.1 (D.lo t.1) = D.start t.2.1 (D.lo t.1) ∧
      st t.2.1 (D.lo (DecoLetter.dual t).1) = D.start t.2.1 (D.lo (DecoLetter.dual t).1))
    (O : ℕ → DecoSel R R.Perms) :
    ∀ (c : CExpr S) (off : ℕ),
      oracleTurns hr (decoAlg P ({ D with start := st } : DecoReading R)) O c off =
        oracleTurns hr (decoAlg P D) O c off
  | .comp f g, off => by
      simp only [oracleTurns]
      rw [oracleTurns_start_congr h O f off, oracleTurns_start_congr h O g _]
  | .tensor f g, off => by
      simp only [oracleTurns]
      rw [oracleTurns_start_congr h O f off, oracleTurns_start_congr h O g _]
  | .table _ _ _, off => congrArg (selTurns hr) (den_start_congr P D st h (O off))
  | .identity _, off => congrArg (selTurns hr) (den_start_congr P D st h (O off))
  | .cup _, off => congrArg (selTurns hr) (den_start_congr P D st h (O off))
  | .cap _, off => congrArg (selTurns hr) (den_start_congr P D st h (O off))
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .select _, _ => rfl

end Den

section Typed

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}

/-- **Every letter of a word of the typed decorated program is a letter of a word of the program typed at a lift**,
with its label (Lemma 13.25). -/
theorem mem_word_typedDecoProgram (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (j : ℕ)
    (t : DecoLetter) (ht : t ∈ (typedDecoProgram T lo tl P).word j) :
    ∃ i, ∃ u ∈ P.word i, ∃ m : H, t.1 = tl u.1 m ∧ t.2.1 = u.2.1 := by
  by_cases hj : j < (typedDecoProgram T lo tl P).length
  · rcases typedDecoProgram_addr_cases T lo tl P hj with rfl | ⟨i, -, l, rfl⟩
    · rw [word_typedDecoProgram_zero] at ht
      exact absurd ht List.not_mem_nil
    · have e := decoWordAt_typedDecoProgram (T := T) (lo := lo) (tl := tl) P i true l
      simp only [decoWordAt, typedDecoPort, ↓reduceIte] at e
      rw [e] at ht
      obtain ⟨u, hu, m, h1, h2⟩ := mem_typedDecoPortWord (T := T) (P := P) hmate hdual i true l t ht
      exact ⟨i, u, by simpa [decoWordAt] using hu, m, h1, h2⟩
  · rw [DecoProgram.word_of_length_le _ (Nat.le_of_not_lt hj)] at ht
    exact absurd ht List.not_mem_nil

variable {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms)
  (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)

/-- **The turn tuple of the typed oracle is the same at two readings of the decorations whose starts agree at the labels
and letters of the words of the program** (Lemmas 13.25, 14.23 and 14.37), both readings starting dual
letters alike. -/
theorem oracleTurns_tdReading_congr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hun : ∀ l a, untyped (T.lo l a) = a)
    (D₀ D₁ : DecoReading R₀) (P : DecoProgram)
    (h1 : ∀ lab x, (D₁.start lab (lo (dualLetter x))).val = (D₁.start lab (lo x)).val)
    (h0 : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hag : ∀ i, ∀ u ∈ P.word i, (D₁.start u.2.1 (lo u.1)).val = (D₀.start u.2.1 (lo u.1)).val)
    {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d) {n : ℕ} {S : CouponSignature n} (O : ℕ → DecoSel RT RT.Perms)
    (c : CExpr S) (off : ℕ) :
    oracleTurns hr (decoAlg (typedDecoProgram T lo tl P) (tdReading D₁ loT untyped hcount vals P act κ)) O c
        off =
      oracleTurns hr (decoAlg (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)) O
        c off := by
  have hut : ∀ x m, untyped (loT (tl x m)) = lo x := fun x m => by rw [hlo, hun]
  have hud : ∀ x m, untyped (loT (dualLetter (tl x m))) = lo (dualLetter x) := fun x m => by
    rw [← hdual, hut]
  refine oracleTurns_start_congr (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
    (tdReading D₁ loT untyped hcount vals P act κ).start hr ?_ O c off
  intro j t ht
  obtain ⟨i, u, hu, m, e1, e2⟩ := mem_word_typedDecoProgram T hmate hdual P j t ht
  have hv := hag i u hu
  constructor
  · apply Fin.ext
    show ((D₁.start t.2.1 (untyped (loT t.1))) : ℕ) = (D₀.start t.2.1 (untyped (loT t.1)) : ℕ)
    rw [e1, e2, hut]
    exact hv
  · apply Fin.ext
    show ((D₁.start t.2.1 (untyped (loT (DecoLetter.dual t).1))) : ℕ) =
      (D₀.start t.2.1 (untyped (loT (DecoLetter.dual t).1)) : ℕ)
    have e3 : (DecoLetter.dual t).1 = dualLetter (tl u.1 m) := by
      rw [← e1]
      rfl
    rw [e3, e2, hud, h1, h0]
    exact hv

end Typed

end SymPlGH.Record.Direct
