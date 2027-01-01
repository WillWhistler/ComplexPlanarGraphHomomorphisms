module

public import SymPlGH.Even.Direct.TD.TDOracleMoved
public import SymPlGH.Even.Direct.Route.RouteMergedRails

/-!
# Values read from a left lift with the same slots select one word

Lemmas 14.23 and 14.37 (the decorated input words of the transports, read from the left lift of the input),
at the typed datum of Lemmas 13.25 and 14.37. A value read from a left lift (`typedSelZ`) is the value
typed at the running lifts of its letters from that lift (`typedSelL_eq_typedSelZ`), and these lifts run inside its
references (`runLiftsIn_runLifts`). So two values over two programs with the same slots, the first typed at those
lifts, select one word read from one left lift (`den_typedSelZ_of_sameSlots`); so do two terms reading the same words
(`den_typedSelZ_of_termsAlong`), and the two steps compose (`den_typedSelZ_of_termsAlong_sameSlots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Run

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

omit [RT.PrincipalReaders] in
/-- **The running lifts of the letters of a term from a lift run inside its references.** -/
theorem runLiftsIn_runLifts {G : Type} (σ : DecoSel R₀ G) (l : H) :
    RunLiftsIn T lo P σ (runLifts l ((decoSelLetters lo P σ).map T.σ)) :=
  runLiftsIn_of_selLiftsFollow T lo P σ _ (selLiftsFollow_of_run T lo P σ _ l
    (List.take_of_length_le (by rw [length_runLifts, List.length_map])))

end Run

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

omit [RT.PrincipalReaders] in
/-- **A term read from a left lift is the term typed at the running lifts of its letters from it.** -/
theorem typedSelZ_eq_typedSelL_runLifts (P : DecoProgram) (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
    (l : H) {u : List (Fin R₀.letters)} (hu : decoSelLetters lo P σ = u) :
    typedSelZ T lo hreaders P (σ.map fun x => x.left) l =
      typedSelL T lo hreaders P (σ.map fun x => x.left) (runLifts l (u.map T.σ)) := by
  subst hu
  refine (typedSelL_eq_typedSelZ T lo hreaders P _ _ l ?_).symm
  rw [decoSelLetters_map]
  exact List.take_of_length_le (by rw [length_runLifts, List.length_map])

/-- **Two values over two programs with the same slots select one word read from one left lift**
(Lemmas 13.25, 14.23 and 14.37 at the typed datum), when the first is typed at the running lifts of
its letters from the lift:
both are read at those lifts, which run inside the references of both (`runLiftsIn_runLifts`), so their data read the
same letters (`forall₂_sameDatum_of_slots`) and `den_typedSelL_of_sameData` applies. -/
theorem den_typedSelZ_of_sameSlots (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (hsl : List.Forall₂ (CutGraph.SameSlot hτ lo) (CutGraph.slotDataM hτ pv P σ) (CutGraph.slotDataM hτ pv P' σ'))
    (l : H) (hty : TypedSelM hτ pv lo P st σ (runLifts l ((decoSelLetters lo P σ).map T.σ))) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelZ T lo hreaders P' (σ'.map fun x => x.left) l) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (σ.map fun x => x.left) l) := by
  have hlet : decoSelLetters lo P σ = decoSelLetters lo P' σ' :=
    decoSelLetters_eq_of_slotsOff hτ pv lo (fun _ => false)
      (hsl.imp fun _ _ h => CutGraph.sameSlotOff_of_sameSlot hτ lo _ h)
  have hin := runLiftsIn_runLifts T lo P σ l
  have hin' : RunLiftsIn T lo P' σ' (runLifts l ((decoSelLetters lo P σ).map T.σ)) := by
    rw [hlet]
    exact runLiftsIn_runLifts T lo P' σ' l
  have hd := CutGraph.forall₂_sameDatum_of_slots hτ pv lo tl (loT := loT) hlo hmate hdual hsl
    (ls := runLifts l ((decoSelLetters lo P σ).map T.σ)) (ls' := runLifts l ((decoSelLetters lo P σ).map T.σ))
    (by rw [CutGraph.usedLifts_of_runLiftsIn T lo P σ _ hin, CutGraph.usedLifts_of_runLiftsIn T lo P' σ' _ hin', hlet])
  rw [typedSelZ_eq_typedSelL_runLifts hτ P σ l rfl, typedSelZ_eq_typedSelL_runLifts hτ P' σ' l hlet.symm]
  exact den_typedSelL_of_sameData hτ pv st hpos hlo hdual hsd D₀ untyped hcount hκ hκ' hty hd

/-- **Two terms reading the same words select one word read from one left lift**, the first typed at the running
lifts of its letters from the lift (`den_typedSelL_of_termsAlong`). -/
theorem den_typedSelZ_of_termsAlong (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : TermsAlong P P' σ σ') (l : H)
    (hty : TypedSelM hτ pv lo P st σ (runLifts l ((decoSelLetters lo P σ).map T.σ))) :
    DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelZ T lo hreaders P' (σ'.map fun x => x.left) l) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (σ.map fun x => x.left) l) := by
  rw [typedSelZ_eq_typedSelL_runLifts hτ P σ l rfl,
    typedSelZ_eq_typedSelL_runLifts hτ P' σ' l (decoSelLetters_of_termsAlong lo h).symm]
  exact den_typedSelL_of_termsAlong hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκ hκ' h hty

/-- **A term reading the words of a second term with the slots of a third selects the word of the third**, all read
from one left lift (Lemmas 14.23 and 14.37 at the typed datum): the second term typed at the running
lifts of its letters, the
first typed with it (`typedSelM_of_termsAlong`), the nodes of the program of the first typed by a twist chosen at
every node. -/
theorem den_typedSelZ_of_termsAlong_sameSlots (st : ℕ × ℕ → H × Fin R₀.letters)
    (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {Pm Pw Pr : DecoProgram} {κw κr : ℕ → H}
    (hκw : ∀ i u, TypesNode T lo st (fun h => (pv h).right) Pw i u →
      TypesNode T lo st (fun h => (pv h).right) Pw i (κw i))
    (hκr : ∀ i u, TypesNode T lo st (fun h => (pv h).right) Pr i u →
      TypesNode T lo st (fun h => (pv h).right) Pr i (κr i))
    {σm σw σr : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : TermsAlong Pm Pw σm σw)
    (hsl : List.Forall₂ (CutGraph.SameSlot hτ lo) (CutGraph.slotDataM hτ pv Pm σm)
      (CutGraph.slotDataM hτ pv Pr σr))
    (l : H) (hty : TypedSelM hτ pv lo Pw st σw (runLifts l ((decoSelLetters lo Pw σw).map T.σ))) :
    DecoSel.den (typedDecoProgram T lo tl Pw) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) Pw act κw)
        (typedSelZ T lo hreaders Pw (σw.map fun x => x.left) l) =
      DecoSel.den (typedDecoProgram T lo tl Pr) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) Pr act κr)
        (typedSelZ T lo hreaders Pr (σr.map fun x => x.left) l) := by
  classical
  let κm : ℕ → H := fun i =>
    if h : ∃ u, TypesNode T lo st (fun h => (pv h).right) Pm i u then h.choose else 1
  have hκm : ∀ i u, TypesNode T lo st (fun h => (pv h).right) Pm i u →
      TypesNode T lo st (fun h => (pv h).right) Pm i (κm i) := by
    intro i u hu
    have he : ∃ u, TypesNode T lo st (fun h => (pv h).right) Pm i u := ⟨u, hu⟩
    simp only [κm, he, ↓reduceDIte]
    exact he.choose_spec
  have hletm : decoSelLetters lo Pm σm = decoSelLetters lo Pw σw := decoSelLetters_of_termsAlong lo h
  have htym : TypedSelM hτ pv lo Pm st σm (runLifts l ((decoSelLetters lo Pm σm).map T.σ)) := by
    rw [hletm]
    exact (typedSelM_of_termsAlong hτ pv st hpos hlo hmate hdual hsd h _).mpr hty
  rw [den_typedSelZ_of_termsAlong hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκm hκw h l htym]
  exact (den_typedSelZ_of_sameSlots hτ pv st hpos hlo hmate hdual hsd D₀ untyped hcount hκm hκr hsl l htym).symm

end Den

end SymPlGH.Record.Direct
