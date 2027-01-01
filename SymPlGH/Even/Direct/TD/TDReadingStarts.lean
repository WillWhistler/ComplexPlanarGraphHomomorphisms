module

public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge
public import SymPlGH.Even.Direct.Replay.ReplayLiveStarts

/-!
# The reading of the starts at the typed datum

Lemmas 14.34 and 14.37, at the typed datum (Lemmas 14.24 and 14.34). The reading
of the starts starts a label at a letter at the slot of the label modulo the readers of the letter, so two letters with
as many readers are started alike (`startsReading_start_congr`). At the typed datum the reading of a reading of the
decorations with this property starts a typed letter and its dual alike, when they have one sort
(`tdReading_start_dual`; the premise `hstart` of `dualLaw_tdMemberReading`). The reader of the word nodes at the typed
datum reads the empty term as the empty word (`tdWordReader_lit`), and reads the read cups and read caps by the
members from the lift of their word (`tdWordReader_cup`, `tdWordReader_cap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section Starts

variable {R : RecordDatum L}

/-- **The reading of the starts starts two letters with as many readers alike.** -/
theorem startsReading_start_congr (X : CompressedExpansion R.signature) (ws : WordProgram)
    (letterCup : ∀ a : Letter, OExpr R.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    (hpos : ∀ a, 0 < R.readerCount a) (mk : StartMarks) (c : CExpr R.signature) {d : ℕ} (y t : List (Fin d))
    (decoVal : ℕ → R.Perms) (lab : ℕ × ℕ) {a b : Fin R.letters} (h : R.readerCount a = R.readerCount b) :
    ((startsReading X ws letterCup hpos mk c y t decoVal).start lab a : ℕ) =
      (startsReading X ws letterCup hpos mk c y t decoVal).start lab b := by
  show marksSlot X ws letterCup mk c y t lab % R.readerCount a = marksSlot X ws letterCup mk c y t lab % R.readerCount b
  rw [h]

end Starts

section Typed

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H)

/-- **The typed reading starts a typed letter and its dual alike** when the reading of the decorations starts letters
with as many readers alike and the typed letter and its dual have one sort. -/
theorem tdReading_start_dual [RT.PrincipalReaders]
    (hD : ∀ lab a b, R₀.readerCount a = R₀.readerCount b → (D₀.start lab a : ℕ) = D₀.start lab b)
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) :
    ∀ lab y, ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab
        ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).lo (dualLetter y)) : ℕ) =
      (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start lab
        ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).lo y) := by
  intro lab y
  show (D₀.start lab (untyped (loT (dualLetter y))) : ℕ) = D₀.start lab (untyped (loT y))
  apply hD
  rw [hcount, hcount]
  show RT.readerCount _ = RT.readerCount _
  rw [RT.readerCount_eq_slots, RT.readerCount_eq_slots, hsd]

variable (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (outP : CExpr R₀.signature → H)

/-- **The reader of the word nodes at the typed datum reads the empty term as the empty word.** -/
theorem tdWordReader_lit : ∀ (lam : H) (J : CExpr R₀.signature),
    tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP lam J (.lit []) = [] := by
  intro lam J
  cases J <;> rfl

/-- **The reader of the word nodes at the typed datum reads a read cup by the members from the lift of its word.** -/
theorem tdWordReader_cup : ∀ (lam : H) (q : ℕ × Bool) σ,
    tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP lam (.cup q) σ =
      (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).den P (cupCapLift outP lam (.cup q) : H) σ :=
  fun _ _ _ => rfl

/-- **The reader of the word nodes at the typed datum reads a read cap by the members from the lift of its word.** -/
theorem tdWordReader_cap : ∀ (lam : H) (q : ℕ × Bool) σ,
    tdWordReader T lo tl loT hτ pv D₀ untyped hcount P κ X ws wp outP lam (.cap q) σ =
      (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ).den P (cupCapLift outP lam (.cap q) : H) σ :=
  fun _ _ _ => rfl

end Typed

end SymPlGH.Record.Direct
