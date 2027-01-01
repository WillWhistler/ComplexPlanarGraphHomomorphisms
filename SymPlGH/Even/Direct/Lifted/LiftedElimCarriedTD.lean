module

public import SymPlGH.Even.Direct.Lifted.LiftedElimSlots
public import SymPlGH.Even.Direct.TD.TDCarriedSlots

/-!
# The carried positions at the lifts at the typed datum

Lemma 14.34, read at the typed datum (Lemmas 14.34 and 14.37). A position carried at a
variable of an untyped expression read at a right lift is a position carried at the typed datum (`TDCarried`) at a
reader of the typed letter of the variable at its lift (`SlotAtTD`). Every such position reads the slot of its
variable at the carried lift `tdCl` (`carriedSlotsL_td`, from `tdCarried_slot`), so two positions carried at one
variable read one slot (`carriedPairsL_td`, the field `crSlot` of `StepHypsL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation}

section CarriedTD

variable {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters) (d : ℕ)

/-- **A position carried at the typed datum at a variable** (Lemma 14.37): the variable reads a letter
`a₀`, its code `v` is carried at the typed datum by a reader of a typed letter of `a₀`. The lift of the variable does
not enter: the sort of the reader is the sort of the global slot of the carried letter, the sort of its typed letter at
its carried lift `tdCl` (`slotAtTD_of_typed`), and the typed letters of a word read at the lift of their atom need not
have it. -/
def SlotAtTD (_l : H) (k : Option (Fin R₀.letters)) (v : ℕ) (t : ℕ × ℕ × Bool)
    (g : RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Prop :=
  ∃ (a₀ : Fin R₀.letters) (v' : Fin d) (l₀ : H), k = some a₀ ∧ v = v'.val ∧
    TDCarried T lo hτ pv D₀ P st (CExpr.read (S := RT.signature) (T.lo l₀ a₀)) [v'] t 0 g

variable {T lo tl loT hτ pv D₀ untyped hcount P κ st d}

/-- **The carried positions at the lifts read their slots at `tdCl`** (Lemmas 14.34 and 14.37). -/
theorem carriedSlotsL_td [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (outP : CExpr R₀.signature → H) :
    CarriedSlotsL (d := d) P (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ)
      (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H))
      (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) := by
  intro ρ c y t i g u hCr hu
  obtain ⟨k, l, -, -, a₀, v', l₀, -, hv, hT⟩ := hCr
  obtain ⟨t', ht', hs⟩ := tdCarried_slot T lo tl loT hτ pv D₀ untyped hcount P κ st I hT
  rw [hu] at ht'
  obtain rfl := Option.some.inj ht'
  rw [hv]
  exact hs.symm

/-- **Two positions carried at one variable read one slot at the lifts** (the field `crSlot` of `StepHypsL` at the
typed datum). -/
theorem carriedPairsL_td [RT.PrincipalReaders]
    (I : TDInputs T lo tl loT hτ pv D₀ untyped P κ st) (outP : CExpr R₀.signature → H) :
    CarriedPairsL (d := d) P (rdTD T lo tl loT hτ pv D₀ untyped hcount P κ)
      (fun _ t g => (tdCl T lo tl loT hτ pv D₀ untyped hcount P κ t g : H))
      (VarCarriedL (d := d) outP (SlotAtTD T lo hτ pv D₀ P st d)) :=
  carriedPairsL_of_slots (carriedSlotsL_td I outP)

end CarriedTD

end SymPlGH.Record.Direct
