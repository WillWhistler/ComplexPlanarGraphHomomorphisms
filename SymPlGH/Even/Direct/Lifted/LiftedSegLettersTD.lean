module

public import SymPlGH.Even.Direct.Lifted.LiftedTDLetters
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeAtoms

/-!
# The words of a recipe read at the typed datum at the lifts

Lemma 14.37, read at the lifts (Lemma 14.34).

The words of a recipe read by the members at the typed datum from the left lifts of their words have their typed
letters there (`segLettersL_rdTD`, the condition `SegLettersL`).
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
variable [Fintype H] {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)

/-- **The words of a recipe read by the members at the typed datum from the left lifts of their words have their typed
letters** (the condition `SegLettersL`). -/
theorem segLettersL_rdTD (hlt : ∀ x l, loT (tl x l) = T.lo l (lo x)) (outP : CExpr R₀.signature → H)
    (X : CompressedExpansion R₀.signature) (ws : WordProgram) (hX : X.letterOf = lo)
    (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (PW : ℕ → DecoWord) (hPW : ∀ a, (PW a).map Prod.fst = ws.word a) :
    SegLettersL T (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ) P outP
      (fun (lam : H) (q : ℕ × Bool) => (permLift (outP (.identity q)) lam : H)) ws X segs PW := by
  intro lam q ms ev hlab hl
  rw [letters_den_rdTD T lo tl loT hτ pv D₀ untyped hcount P κ hlt _ _ ms ev hl, hX]
  congr 1
  cases hq : q.2
  · simp [portSegsAt, hq, hlab, portWordAt, ← hPW]
  · simp [portSegsAt, hq, segDecoWord_dualSegs, hlab, portWordAt, WordNode.dualWord, DecoLetter.dual,
      List.map_reverse, ← hPW, Function.comp_def]

end SymPlGH.Record.Direct
