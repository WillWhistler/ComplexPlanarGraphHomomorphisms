module

public import SymPlGH.Even.Direct.Cut.CutRunData
public import SymPlGH.Even.Direct.DecoSlots

/-!
# The slot data of a value read off its slots

See Lemmas 14.34 and 14.37. The slot data of a value at the typed datum (`slotDataM`: every letter of a reference
with its label and the value of the member times its decorations, every explicit letter) are its slots in the group
`RT.Perms ⋊ H` (`DecoSel.slots`), each read as a datum (`slotToDatum`), when the value repeats no reference
(`slotDataM_eq_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **A slot read as a datum**: a letter of a node with its label and its accumulated member, or an explicit selected
letter. -/
def slotToDatum : SlotItem R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → SlotDatum hτ
  | .inl s => .inr s
  | .inr x => .inl ((x.1, x.2.1), x.2.2)

omit [Fintype H] in
/-- **The slot data of a value without repeated references are its slots**, read as data. -/
theorem slotDataM_eq_slots (P : DecoProgram) :
    ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H), NoDupRef σ →
      slotDataM hτ pv P σ = (DecoSel.slots P pv σ).map (slotToDatum hτ)
  | .lit s, _ => by
      simp only [slotDataM, DecoSel.slots, List.map_map]
      rfl
  | .ref j x b, _ => by
      simp only [slotDataM, DecoSel.slots, List.map_map]
      rfl
  | .cat x y, h => by
      simp only [slotDataM, DecoSel.slots, List.map_append, slotDataM_eq_slots P x h.1, slotDataM_eq_slots P y h.2]
  | .dupRef _ _ _ _, h => h.elim

end Slots

section Shift

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} [Group G]

/-- **A term moved with a standalone program placed after `P` has the slots it had there.** -/
theorem slots_append_shiftRefs (P Q : DecoProgram) (dv : ℕ → G) : ∀ σ : DecoSel R G,
    DecoSel.slots (P ++ Q.shiftRefs P.length) dv (σ.shiftRefs P.length) = DecoSel.slots Q dv σ
  | .lit _ => rfl
  | .ref i g b => by simp only [DecoSel.shiftRefs, DecoSel.slots, decoWordAt_append_shiftRefs]
  | .cat x y => by
      simp only [DecoSel.shiftRefs, DecoSel.slots, slots_append_shiftRefs P Q dv x, slots_append_shiftRefs P Q dv y]
  | .dupRef s i g b => by simp only [DecoSel.shiftRefs, DecoSel.slots, decoWordAt_append_shiftRefs]

end Shift

end CutGraph

end SymPlGH.Record.Direct
