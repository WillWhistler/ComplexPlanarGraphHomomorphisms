module

public import SymPlGH.Even.Direct.Cut.CutRunData

/-!
# The lifts used by two values with slots paired off

Lemma 14.37, at the typed datum of Lemma 13.25. When the lifts run inside the references
of a value, the lifts it uses are the lifts of its letters, whatever the way it cuts them into references. So two
values with as many letters, each with the lifts running inside its references, use the same lifts
(`usedLifts_eq_of_runLiftsIn`), in particular two values whose slots pair off (`usedLifts_eq_of_slotsOff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)

/-- **Two values with as many letters, the lifts running inside their references, use the same lifts.** -/
theorem usedLifts_eq_of_runLiftsIn {M M' : Type} {P P' : DecoProgram} {σ : DecoSel R₀ M} {σ' : DecoSel R₀ M'}
    {ls : List H} (h : RunLiftsIn T lo P σ ls) (h' : RunLiftsIn T lo P' σ' ls)
    (hlen : (decoSelLetters lo P σ).length = (decoSelLetters lo P' σ').length) :
    CutGraph.usedLifts T lo P σ ls = CutGraph.usedLifts T lo P' σ' ls := by
  rw [CutGraph.usedLifts_of_runLiftsIn T lo P σ ls h, CutGraph.usedLifts_of_runLiftsIn T lo P' σ' ls h', hlen]

variable {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **Two values whose slots pair off the rails, the lifts running inside their references, use the same lifts.** -/
theorem usedLifts_eq_of_slotsOff (rail : Letter → Bool) {P P' : DecoProgram}
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H}
    (hslots : List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) (CutGraph.slotDataM hτ pv P σ)
      (CutGraph.slotDataM hτ pv P' σ'))
    (h : RunLiftsIn T lo P σ ls) (h' : RunLiftsIn T lo P' σ' ls) :
    CutGraph.usedLifts T lo P σ ls = CutGraph.usedLifts T lo P' σ' ls := by
  refine usedLifts_eq_of_runLiftsIn T lo h h' ?_
  rw [← CutGraph.length_slotDataM hτ pv lo P σ, ← CutGraph.length_slotDataM hτ pv lo P' σ']
  exact hslots.length_eq

end Lifts

end SymPlGH.Record.Direct
