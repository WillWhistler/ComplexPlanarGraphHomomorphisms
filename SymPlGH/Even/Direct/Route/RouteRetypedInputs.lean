module

public import SymPlGH.Even.Direct.RouteCore.RouteCoreHandles

/-!
# The letters of a retyped input of the walk

Lemma 14.37, read at the lifts of the letters (Section 13: an input read
at a right lift is retyped from the left lift of its untyped letters).

Where retyping types the letters, an input retyped at a right lift has the typed word of its untyped letters from
their left lift, and as many letters as its untyped word (`letters_rtR_typed`): the premises on the input of the
program of the island-core entries (`kfOP_run_letters`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Retyped

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a)
  (un : Fin RT.letters → Fin R₀.letters) (hun : ∀ x, RT.readerCount x = readers (un x))
  (act : H → RT.Perms → RT.Perms) (PT : DecoProgram) (DT : DecoReading RT) (hunlo : ∀ l a, un (T.lo l a) = a)
  (hS : T.ActsOnSorts readers hreaders act)
  (hcons : ∀ (a : ℕ) (m : RT.Perms) (b : Bool), SelWord.letters (DecoSel.den PT DT (.ref a m b)) =
    T.word ((SelWord.letters (DecoSel.den PT DT (.ref a m b))).map un) (refLift T un PT DT a b))
  (lo : Letter → Fin R₀.letters) (P : DecoProgram)

local notation "AL" => liftSelTyped T readers hreaders un hun act PT DT hunlo hS hcons

/-- **A retyped input has the typed word of its untyped letters from their left lift, and as many letters**, where
retyping types the letters (`hrtL`): the untyped letters of the input being the word `w`, the letters of the retyped
term are the typed word of their own untyped letters from the left lift of `w` at the right lift. -/
theorem letters_rtR_typed (hact1 : ∀ g, act 1 g = g)
    (hrtL : ∀ (l : H) (σ : DecoSel RT RT.Perms), EvenProg.NoDupRef σ →
      SelWord.letters (DecoSel.den PT DT (retypeRef T readers hreaders un hun act PT DT lo P l σ)) =
        T.word ((untypeSel readers un hun (DecoSel.den PT DT σ)).map Sigma.fst) l)
    (ρ : H) (τ : (AL).Sel) {w : List (Fin R₀.letters)} (hw : TSel.letters ((AL).den τ) = w) :
    SelWord.letters (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1) =
        T.word ((SelWord.letters (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ
          τ).1)).map un) (leftLift T.σ w ρ) ∧
      (DecoSel.den PT DT (rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P ρ τ).1).length = w.length := by
  have h := letters_rtR T readers hreaders un hun act PT DT hunlo hS hcons lo P hact1 hrtL ρ τ
  rw [hw] at h
  refine ⟨by rw [h, map_un_word T un hunlo], ?_⟩
  have hl := congrArg List.length h
  rw [LiftedLetters.length_word] at hl
  simpa [SelWord.letters] using hl

end Retyped

end SymPlGH.Record.Direct
