module

public import SymPlGH.Even.Direct.DenLetterValues
public import SymPlGH.Even.Direct.Route.RouteMergedRails

/-!
# Two values with the same slots at lifts running inside their references

Lemmas 14.22, 14.23 and 14.37 (the enlarged leaf of an island core reads every letter of its target
word at its four slots), at the typed datum of Lemmas 13.25 and 14.37.

At the leaf of an island core the lifts of the turn coordinates are the lifts of a leaf, which do not run along the
letters of its value; every reference of the value has at most one letter, so the lifts run inside the references.
Two values with the same slots, read at lifts running inside the references of both, use the lifts of their letters
(`usedLifts_of_runLiftsIn`) at the same letters, so their data read the same selected letters
(`forall₂_sameDatum_of_slots`) and they select one word, the first typed (`den_typedSelL_of_slotDataM_in`). Together
with the values along one path at lifts running along their letters (`den_typedSelL_of_slotDataM`), this gives one
word at either kind of lifts (`den_typedSelL_of_slotDataM_or`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **Two values over two programs with the same slots select one word at lifts running inside the references of
both** (Lemmas 14.22, 14.23 and 14.37 at the typed datum; Lemmas 13.25 and 14.37): the lifts used are the lifts of
the letters, which are the same, so the data read the same selected letters, and the second value, typed with the
first, selects the same word. -/
theorem den_typedSelL_of_slotDataM_in (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (hsl : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ) {ls : List H}
    (hin : RunLiftsIn T lo P σ ls) (hin' : RunLiftsIn T lo P' σ' ls) (hty : TypedSelM hτ pv lo P st σ ls) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) := by
  have hrefl : List.Forall₂ (CutGraph.SameSlot hτ lo) (CutGraph.slotDataM hτ pv P σ)
      (CutGraph.slotDataM hτ pv P' σ') := by
    rw [hsl]
    refine List.forall₂_same.mpr fun s _ => ?_
    cases s with
    | inl d => exact ⟨rfl, rfl, rfl⟩
    | inr x => rfl
  have hlet := decoSelLetters_eq_of_slotsOff hτ pv lo (fun _ => false)
    (hrefl.imp fun _ _ hs => CutGraph.sameSlotOff_of_sameSlot hτ lo _ hs)
  have hd := CutGraph.forall₂_sameDatum_of_slots hτ pv lo tl (loT := loT) hlo hmate hdual hrefl (ls := ls) (ls' := ls)
    (by rw [CutGraph.usedLifts_of_runLiftsIn T lo P σ ls hin, CutGraph.usedLifts_of_runLiftsIn T lo P' σ' ls hin',
      hlet])
  exact den_typedSelL_of_sameData hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hty hd

/-- **Two values along one path over two programs with the same slots select one word** at lifts running along the
letters of the first (`den_typedSelL_of_slotDataM`) or running inside the references of both
(`den_typedSelL_of_slotDataM_in`). -/
theorem den_typedSelL_of_slotDataM_or (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ) (hp' : PathTerm σ')
    (hsl : CutGraph.slotDataM hτ pv P' σ' = CutGraph.slotDataM hτ pv P σ) {ls : List H}
    (hrun : RunsAlong T ls (decoSelLetters lo P σ) ∨ RunLiftsIn T lo P σ ls ∧ RunLiftsIn T lo P' σ' ls)
    (hty : TypedSelM hτ pv lo P st σ ls) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls) := by
  rcases hrun with h | ⟨h, h'⟩
  · exact den_typedSelL_of_slotDataM hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκ hκ' hp hp' hsl h hty
  · exact den_typedSelL_of_slotDataM_in hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκ hκ' hsl h h' hty

end Den

end SymPlGH.Record.Direct
