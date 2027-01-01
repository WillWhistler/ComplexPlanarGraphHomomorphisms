module

public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge

/-!
# A typed term read at lifts of its references

Lemma 14.37, read at the typed datum (Lemmas 14.24 and 14.37).

A typed term read at the typed reading reads every reference by the members from the lift of its first letter, and an
explicit word as its letters typed at their lifts (`denAtL`), whatever the lifts of the references are: the lifts need
not run along the term (`den_typedSelL_eq_denAtL`). This covers the values of the island leaves, read at the lifts of a
leaf (`leafLiftsL`), where the dual letter of a letter is read at the lift after the letter and the letter again at its
own lift. Where the lifts do run along the term from a lift, the reading is the reading of the members from that lift
(`den_typedSelL_eq_den`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section TDReadL

variable {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)

local notation "𝕄" => RT.Perms ⋊[actHom hτ.act hτ.mul] H
local notation "𝓡" => rdTD T lo tl loT hτ pv D₀ untyped hcount P κ

/-- **A term read by the members at given lifts of its letters**: a reference from the lift of its first letter, an
explicit word typed at the lifts of its letters, a concatenation part by part, the second part at the lifts after the
letters of the first. -/
def denAtL : List H → DecoSel R₀ 𝕄 → SelWord RT
  | ls, .lit s => T.selWordL R₀.readerCount hreaders s ls
  | ls, .ref j x b => (𝓡).readWord (refLiftL P j b ls : H) x (decoWordAt P j b)
  | ls, .cat x y => denAtL ls x ++ denAtL (ls.drop (decoSelLetters lo P x).length) y
  | _, .dupRef _ _ _ _ => []

/-- **A typed term read at the lifts of its references is the term read by the members there** (Lemmas 14.24 and 14.37):
typed at the lifts of its letters (`TypedSelLM`), without repeated reference, the typed term of a term with members at
the lifts, read at the typed reading, reads every reference by the members from the lift of its first letter. -/
theorem den_typedSelL_eq_denAtL (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) :
    ∀ (σ : DecoSel R₀ 𝕄) (ls : List H), EvenProg.NoDupRef σ → TypedSelLM hτ st pv P (lo := lo) σ ls →
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
          (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) = denAtL T lo tl loT hτ pv D₀ untyped hcount P κ ls σ
  | .lit s, ls, _, _ => rfl
  | .ref j x b, ls, _, hty => by
      by_cases he : (decoWordAt P j b).length = 0
      · have h₁ : typedDecoPortWord T lo tl P j b (refLiftL P j b ls) = [] :=
          List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        have h₂ : decoWordAt P j b = [] := List.eq_nil_of_length_eq_zero he
        simp only [DecoSel.map, typedSelL, DecoSel.den_ref, decoWordAt_typedDecoProgram, h₁, List.map_nil]
        show [] = (𝓡).readWord (refLiftL P j b ls : H) x (decoWordAt P j b)
        rw [h₂]
        rfl
      · have hl : refLiftL P j b ls = ls.headD 1 := by simp only [refLiftL, he, ↓reduceIte]
        have hty' : TypesPort T lo st (fun h => (pv h).right) P (j, b) (refLiftL P j b ls * x.right) := by
          rw [hl]
          exact hty
        have hRW := readWord_memberRef hτ pv I.pos I.lo_tl I.mate I.dual I.sortDual D₀ untyped hcount P κ st
          I.typed j b (refLiftL P j b ls) x hty'
        show DecoSel.den _ _ (.ref (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).1 x.left
          (typedDecoPort T lo P (j, b) (refLiftL P j b ls)).2) =
          (𝓡).readWord (refLiftL P j b ls : H) x (decoWordAt P j b)
        rw [hRW]
        rfl
  | .cat x y, ls, hnd, hty => by
      obtain ⟨hx, hy⟩ := hty
      simp only [DecoSel.map, typedSelL, DecoSel.den_cat, decoSelLetters_map]
      rw [den_typedSelL_eq_denAtL I x ls hnd.1 hx, den_typedSelL_eq_denAtL I y _ hnd.2 hy]
      rfl
  | .dupRef _ _ _ _, _, hnd, _ => absurd hnd id

end TDReadL

end SymPlGH.Record.Direct
