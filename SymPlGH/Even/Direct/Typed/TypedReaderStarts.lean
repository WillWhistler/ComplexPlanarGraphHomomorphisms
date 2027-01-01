module

public import SymPlGH.Even.Direct.DecoStartCongr
public import SymPlGH.Even.Direct.InputsReader

/-!
# The typed terms and the reader of the inputs at another start field

Lemmas 14.34 and 14.37, at the typed datum (Lemmas 13.25 and 14.37). A term of the typed
decorated program reads the start field of the reading of the decorations only at the labels and letters of the words
of the program and of their duals (`den_start_congr`, `mem_word_typedDecoProgram`). So at two readings whose starts
agree at the labels and letters of the words of the program, both starting dual letters alike, every typed term has
the same value (`den_tdReading_congr`), and the reader of the inputs is the same (`typedInputReader_tdReading_congr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Typed

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {untyped : Fin RT.letters → Fin R₀.letters}
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms)
  (act : H → RT.Perms → RT.Perms) (κ : ℕ → H)

/-- **A typed term has the same value at two readings of the decorations whose starts agree at the labels and letters
of the words of the program** (Lemmas 13.25, 14.34 and 14.37), both readings starting dual letters alike. -/
theorem den_tdReading_congr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hun : ∀ l a, untyped (T.lo l a) = a)
    (D₀ D₁ : DecoReading R₀) (P : DecoProgram)
    (h1 : ∀ lab x, (D₁.start lab (lo (dualLetter x))).val = (D₁.start lab (lo x)).val)
    (h0 : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hag : ∀ i, ∀ u ∈ P.word i, (D₁.start u.2.1 (lo u.1)).val = (D₀.start u.2.1 (lo u.1)).val)
    (σ : DecoSel RT RT.Perms) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₁ loT untyped hcount vals P act κ) σ =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ) σ := by
  have hut : ∀ x m, untyped (loT (tl x m)) = lo x := fun x m => by rw [hlo, hun]
  have hud : ∀ x m, untyped (loT (dualLetter (tl x m))) = lo (dualLetter x) := fun x m => by
    rw [← hdual, hut]
  refine den_start_congr (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
    (tdReading D₁ loT untyped hcount vals P act κ).start ?_ σ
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

/-- **The reader of the inputs is the same at two readings of the decorations whose starts agree at the labels and
letters of the words of the program** (Lemmas 13.25, 14.34 and 14.37), both readings starting dual letters
alike: it reads typed terms of the typed decorated program (`den_tdReading_congr`). -/
theorem typedInputReader_tdReading_congr (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hun : ∀ l a, untyped (T.lo l a) = a)
    (D₀ D₁ : DecoReading R₀) (P : DecoProgram)
    (h1 : ∀ lab x, (D₁.start lab (lo (dualLetter x))).val = (D₁.start lab (lo x)).val)
    (h0 : ∀ lab x, (D₀.start lab (lo (dualLetter x))).val = (D₀.start lab (lo x)).val)
    (hag : ∀ i, ∀ u ∈ P.word i, (D₁.start u.2.1 (lo u.1)).val = (D₀.start u.2.1 (lo u.1)).val)
    (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (inProgram : CExpr R₀.signature → H)
    (mr : MemberReading R₀ RT) (proj : mr.M → RT.Perms) :
    typedInputReader T lo hreaders P (typedDecoProgram T lo tl P) (tdReading D₁ loT untyped hcount vals P act κ) inProgram
        mr proj =
      typedInputReader T lo hreaders P (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
        inProgram mr proj := by
  funext ρ J σ
  exact den_tdReading_congr T hcount vals act κ hmate hdual hlo hun D₀ D₁ P h1 h0 hag _

end Typed

end SymPlGH.Record.Direct
