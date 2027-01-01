module

public import SymPlGH.Even.Direct.Route.RouteMergedRails

/-!
# Values with the same slots are typed together

Lemma 14.37, at the merged values of Lemmas 14.34 and 14.37.

Two values with the same slot data, over two programs, both following the same lifts, have data reading the same
selected letters (`CutGraph.forall₂_sameDatum_of_slots`); data reading the same letter are typed together
(`datumTyped_congr`), and a value is typed exactly when its data are (`typedSelM_iff_datumTyped`). So a value with the
slots of a typed value, both following the same lifts, is typed (`typedSelM_of_slotData_eq`): at a key without rails,
the merged value of the route, whose slots are those of the value of the instrumented elimination, is typed when that
value is.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **A value with the slots of a typed value, both following the same lifts, is typed** (Lemma 14.37): over
two programs, read at the same lifts running inside the references of both. -/
theorem typedSelM_of_slotData_eq (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (st : ℕ × ℕ → H × Fin R₀.letters)
    {Q P : DecoProgram} {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls : List H}
    (hslots : CutGraph.slotDataM hτ pv Q σ = CutGraph.slotDataM hτ pv P σ')
    (hfQ : SelLiftsFollow T lo Q σ ls) (hfP : SelLiftsFollow T lo P σ' ls)
    (h : TypedSelM hτ pv lo P st σ' ls) : TypedSelM hτ pv lo Q st σ ls := by
  have hrefl : List.Forall₂ (CutGraph.SameSlot hτ lo) (CutGraph.slotDataM hτ pv Q σ)
      (CutGraph.slotDataM hτ pv P σ') := by
    rw [hslots]
    refine List.forall₂_same.mpr fun s _ => ?_
    cases s with
    | inl d => exact ⟨rfl, rfl, rfl⟩
    | inr x => rfl
  have hlet := decoSelLetters_eq_of_slotsOff hτ pv lo (fun _ => false)
    (hrefl.imp fun _ _ hs => CutGraph.sameSlotOff_of_sameSlot hτ lo _ hs)
  have hd := CutGraph.forall₂_sameDatum_of_slots hτ pv lo tl (loT := loT) hlo hmate hdual hrefl (ls := ls) (ls' := ls)
    (by rw [CutGraph.usedLifts_of_runLiftsIn T lo Q σ ls (runLiftsIn_of_selLiftsFollow T lo Q σ ls hfQ),
      CutGraph.usedLifts_of_runLiftsIn T lo P σ' ls (runLiftsIn_of_selLiftsFollow T lo P σ' ls hfP), hlet])
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have hP := (typedSelM_iff_datumTyped hτ pv (lo := lo) (tl := tl) (loT := loT) P st hsortR hlo hsd σ' ls).mp h
  refine (typedSelM_iff_datumTyped hτ pv (lo := lo) (tl := tl) (loT := loT) Q st hsortR hlo hsd σ ls).mpr
    fun d hdm => ?_
  obtain ⟨d', hd'm, hs⟩ := exists_mem_of_forall₂ hd d hdm
  exact (datumTyped_congr hτ (st := st) hpos hs).mpr (hP d' hd'm)

end Slots

end SymPlGH.Record.Direct
