module

public import SymPlGH.Even.Direct.Lifted.LiftedElimReads
public import SymPlGH.Even.Direct.Lifted.LiftedOracleBridge

/-!
# The carried slots and the empty words at the lifts

Lemma 14.34: a position carried at a variable reads, at its carried lift, the slot of
that variable (`CarriedSlotsL`). Two positions carried at one variable then read one slot (`carriedPairsL_of_slots`),
in particular for the carried positions at the lifts that ask exactly this at every variable (`carriedPairsL_var`).
The reader of the typed oracle at the lifts reads the empty word as empty (`typedSlotReader_lit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CarriedSlots

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] {d : ℕ} (P : DecoProgram) (mr : MemberReading R₀ RT)
  (cl : H → ℕ × ℕ × Bool → mr.M → mr.Lift)

/-- **A carried position reads the slot of its variable at its carried lift** (as `CarriedSlotsR`, at every right
lift): the letter at the coordinate `t` of the program, read at the carried lift under the member `g`, has the slot of
the code of the variable. -/
def CarriedSlotsL (Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop) : Prop :=
  ∀ (ρ : H) c y (t : ℕ × ℕ × Bool) (i : ℕ) (g : mr.M) (u : DecoLetter), Cr ρ c y t i g →
    (decoWordAt P t.1 t.2.2)[t.2.1]? = some u → ((mr.sel (cl ρ t g) g u).2 : ℕ) = slotVal y i

variable {P mr cl}

omit [Group H] in
/-- **Two positions carried at one variable read one slot** when every carried position reads the slot of its
variable. -/
theorem carriedPairsL_of_slots {Cr : H → CExpr R₀.signature → List (Fin d) → (ℕ × ℕ × Bool) → ℕ → mr.M → Prop}
    (h : CarriedSlotsL P mr cl Cr) : CarriedPairsL P mr cl Cr :=
  fun ρ c y tE tL i gE gL uE uL hE hL lE lL => (h ρ c y tE i gE uE hE lE).trans (h ρ c y tL i gL uL hL lL).symm

end CarriedSlots

section EmptyWords

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
  (lo : Letter → Fin R₀.letters) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (P : DecoProgram) (PT : DecoProgram) (DT : DecoReading RT)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (wp : CExpr R₀.signature → List ℕ)
  (mr : MemberReading R₀ RT) (proj : mr.M → RT.Perms)

/-- **The reader of the typed oracle at the lifts reads the empty word as empty** (the field `wordsEmpty` of
`StepHypsL`). -/
theorem typedSlotReader_lit (lam : H) (J : CExpr R₀.signature) :
    typedSlotReader T lo hreaders P PT DT X ws wp mr proj lam J (.lit []) = [] := rfl

end EmptyWords

end SymPlGH.Record.Direct
