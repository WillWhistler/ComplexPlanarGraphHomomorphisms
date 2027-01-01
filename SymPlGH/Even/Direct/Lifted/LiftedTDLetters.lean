module

public import SymPlGH.Even.Direct.TD.TDCarriedTyping
public import SymPlGH.Even.Direct.TD.TDReaders
public import SymPlGH.Even.Direct.Lifted.LiftedElimInv

/-!
# The letters of the members read at the typed datum at a lift

Lemma 14.37, read at the lifts (Lemma 14.34).

The typed letters of a typed word at a lift are the typed word of its untyped letters at that lift
(`map_loT_typedWordAt`), so a segment list read by the members at the typed datum from a lift has the typed word of
the letters of its decorated word at that lift (`letters_den_rdTD`). A read cup read from the left lift of its output
word and a read cap from the left lift of its input word have their typed letters there (`turnLettersL_cup_rdTD`,
`turnLettersL_cap_rdTD`, the condition `TurnLettersL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters)

/-- **The typed letters of a typed word are the typed word of its letters.** -/
theorem map_loT_typedWordAt (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) :
    ∀ (w : Word) (l : H), (typedWordAt T lo tl w l).map loT = T.word (w.map lo) l
  | [], _ => rfl
  | x :: w, l => by
      simp only [typedWordAt, List.map_cons, hlt, map_loT_typedWordAt hlt w]
      rfl

variable [Fintype H] {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)

/-- **A segment list read by the members at the typed datum from a lift has the typed word of its letters there.** -/
theorem letters_den_rdTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (l0 : H) (l : List (ℕ × Bool × Bool × ℕ))
    (ms : List AccTerm) (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (hl : l.length = ms.length) :
    SelWord.letters ((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).den P l0 ((segSel (R := R₀) l ms).map ev)) =
      T.word (((segDecoWord P l).map Prod.fst).map lo) l0 := by
  rw [letters_den_segSel_tdMemberReading T lo tl hreaders _ hτ.act hτ.mul pv P l0 l ms ev hl]
  exact map_loT_typedWordAt T lo tl loT hlt _ l0

/-- **A read cup read by the members at the typed datum from the left lift of its output word has its typed letters**
(the condition `TurnLettersL` at a read cup). -/
theorem turnLettersL_cup_rdTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (inProgram outP : CExpr R₀.signature → H)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hX : X.letterOf = lo) (hws : ∀ a, (P.word a).map Prod.fst = ws.word a) (a : ℕ)
    (l : List (ℕ × Bool × Bool × ℕ)) (hlab : segDecoWord P l = P.word a) (ms : List AccTerm) (hl : l.length = ms.length)
    (ev : AccTerm → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (ρ l0 : H) (hl0 : l0 = permLift (outP (.cup (a, false))) ρ) :
    TurnLettersL T inProgram outP X ws letterCup ρ (.cup (a, false))
      ((rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).den P l0
        ((segSel (R := R₀) (l ++ dualSegs l) (ms ++ ms.reverse)).map ev)) := by
  show SelWord.letters _ = _
  rw [letters_den_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt l0 _ _ ev (by simp [dualSegs, hl]), hl0,
    segDecoWord_append, segDecoWord_dualSegs, hlab, hX]
  congr 1
  simp [portWordAt, WordNode.dualWord, DecoLetter.dual, List.map_reverse, ← hws, Function.comp_def]

end SymPlGH.Record.Direct
