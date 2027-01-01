module

public import SymPlGH.Even.Direct.TD.TDOracleTransfer
public import SymPlGH.Even.Direct.KeyRunLifts
public import SymPlGH.Even.Direct.Elim.ElimMergeTyping
public import SymPlGH.Even.Direct.Cut.CutRunData

/-!
# The typing of the merged values at the rail keys

Lemmas 14.36 and 14.37 (the rails are summed letters, put back into the values of the keys),
read at the typed datum of Section 13 and Lemma 14.37.

A term over a program reads the same words over the program with nodes appended after it (`termsAlong_append_left`),
so a value typed over the program is typed over the longer program, with data reading the same letters
(`typedSelM_append_left`, `selDataM_append_left`). Data reading the same letters are an equivalence
(`sameDatum_trans`, `forall₂_sameDatum_trans`).

At a key one of whose pieces carries a rail, the value of the elimination is typed over the program of the replay at
the lifts of its key; when the data of the merged value read those of the value of the elimination off the summed
letters, the merged value has the data of a typed value over the compact program off the summed letters
(`railKey_typed`). So the hypothesis `hdatT` of `routeTypedMerged_of_data` holds at the rail keys of the turn
coordinates (`hdatT_rail`).

A value whose data off the summed letters are typed is typed, its data on the summed letters at the nodes it reads
being typed by the sorts of the start readers (`typedSelM_of_offData`); so a merged input is itself typed at its input
lift when its data off the summed letters are, at every input key (`hdatI_stretch`).

Slots that are the same off the rails have the same datum letters (`map_slotDatumLetter_of_sameSlotOff`), so two
values with such slots read the same letters (`decoSelLetters_eq_of_slotsOff`); when both follow the same lifts, their
data off the summed letters read the same selected letters, the rails being summed at every lift
(`railKey_data_of_slots`, through `CutGraph.forall₂_sameDatum_filter_of_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Terms over a program with nodes appended -/

section Append

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

end Append

section AppendData

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

end AppendData

/-! ## The rail keys -/

section Rails

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- **A value whose data off the summed letters are typed is typed** (Lemma 14.37): its data on the summed
letters, at the nodes it reads, are typed by the sorts of the start readers there (`datumTyped_of_letters_on`). -/
theorem typedSelM_of_offData [RT.PrincipalReaders] (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (P : DecoProgram) (rd : ℕ → Prop)
    (hq : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt P j b, ∀ m : H, q (T.lo m (lo u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (st u.2.1).2) = RT.letterSort (T.lo m (lo u.1)))
    (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H) (hrefs : RefsIn rd σ)
    (hput : ∀ d ∈ selDataM hτ pv lo tl P σ ls, q (d.letter loT) = false →
      DatumTyped T (fun y => y.right) st loT d) :
    TypedSelM hτ pv lo P st σ ls := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  refine (typedSelM_iff_datumTyped hτ pv P st hsortR hlo hsd σ ls).mpr fun d hd => ?_
  cases hqd : q (d.letter loT) with
  | false => exact hput d hd hqd
  | true => exact datumTyped_of_letters_on hτ pv P st hmate hdual hlo q rd hq σ ls hrefs d hd hqd

/-- **The merged inputs are typed by the stretch typing** (the hypothesis `hdatI` of `routeTypedMerged_of_data_on`;
Lemmas 14.36 and 14.37): at every input key the merged input is itself typed at its input lift when its data
off the summed letters are typed, the off-rail letters of its stretch being put at their lifts by the member of its
part and the decorations. -/
theorem hdatI_stretch [RT.PrincipalReaders] (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (S : SharedPositions R₀) (P₀ : DecoProgram) (rail : Letter → Bool) (origI : ℕ → List (KeyPiece R₀))
    (lifts : List (List H)) (c : CExpr R₀.signature) (rd : ℕ → Prop)
    (hq : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt (compactProg S P₀) j b, ∀ m : H,
      q (T.lo m (lo u.1)) = true → ∀ v : H, RT.letterSort (T.lo v (st u.2.1).2) = RT.letterSort (T.lo m (lo u.1)))
    (hrefs : ∀ off < nWord c,
      RefsIn rd (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off))
    (hput : ∀ off < nWord c, ∀ d ∈ selDataM hτ pv lo tl (compactProg S P₀)
        (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off) (lifts.getD off []),
      q (d.letter loT) = false → DatumTyped T (fun y => y.right) st loT d) :
    ∀ off < nWord c, ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
      TypedSelM hτ pv lo (compactProg S P₀) st σ' ls' ∧
        List.Forall₂ (SameDatum hτ (loT := loT))
          ((selDataM hτ pv lo tl (compactProg S P₀)
            (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off)
            (lifts.getD off [])).filter fun d => !q (d.letter loT))
          ((selDataM hτ pv lo tl (compactProg S P₀) σ' ls').filter fun d => !q (d.letter loT)) :=
  fun off hoff => ⟨_, _, typedSelM_of_offData hτ pv st hpos hlo hmate hdual hsd q _ rd hq _ _ (hrefs off hoff)
    (hput off hoff), List.forall₂_same.mpr fun d _ => sameDatum_refl hτ d⟩

end Rails

/-! ## The data of the rail keys from their slots -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

/-- The datum letter of a slot: the letter of a decorated letter read by `lo`, the letter of an explicit one. -/
def slotDatumLetter : CutGraph.SlotDatum hτ → Fin R₀.letters
  | .inl d => lo d.1.1
  | .inr x => x.1

omit [Fintype H] in
/-- The datum letters of the slots of a value are its letters. -/
theorem map_slotDatumLetter_slotDataM (P : DecoProgram) :
    ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H),
      (CutGraph.slotDataM hτ pv P σ).map (slotDatumLetter hτ lo) = decoSelLetters lo P σ
  | .lit _ => by
      simp only [CutGraph.slotDataM, decoSelLetters, List.map_map]
      rfl
  | .ref _ _ _ => by
      simp only [CutGraph.slotDataM, decoSelLetters, List.map_map]
      rfl
  | .cat x y => by
      simp only [CutGraph.slotDataM, decoSelLetters, List.map_append, map_slotDatumLetter_slotDataM P x,
        map_slotDatumLetter_slotDataM P y]
  | .dupRef _ _ _ _ => rfl

omit [Fintype H] in
/-- Slots that are the same off the rails have the same datum letters. -/
theorem map_slotDatumLetter_of_sameSlotOff (rail : Letter → Bool) :
    ∀ {S S' : List (CutGraph.SlotDatum hτ)}, List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) S S' →
      S.map (slotDatumLetter hτ lo) = S'.map (slotDatumLetter hτ lo)
  | _, _, .nil => rfl
  | .inl _ :: _, .inl _ :: _, .cons hs t => by
      simp only [List.map_cons, map_slotDatumLetter_of_sameSlotOff rail t]
      exact congrArg (· :: _) hs.1
  | .inr _ :: _, .inr _ :: _, .cons hs t => by
      simp only [List.map_cons, map_slotDatumLetter_of_sameSlotOff rail t]
      exact congrArg (fun x : Σ a : Fin R₀.letters, Fin (R₀.readerCount a) => x.1 :: _) hs
  | .inl _ :: _, .inr _ :: _, .cons hs _ => hs.elim
  | .inr _ :: _, .inl _ :: _, .cons hs _ => hs.elim

omit [Fintype H] in
/-- **Two values whose slots are the same off the rails read the same letters.** -/
theorem decoSelLetters_eq_of_slotsOff (rail : Letter → Bool) {Q P : DecoProgram}
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (h : List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) (CutGraph.slotDataM hτ pv Q σ)
      (CutGraph.slotDataM hτ pv P σ')) :
    decoSelLetters lo Q σ = decoSelLetters lo P σ' := by
  rw [← map_slotDatumLetter_slotDataM hτ pv lo Q σ, ← map_slotDatumLetter_slotDataM hτ pv lo P σ']
  exact map_slotDatumLetter_of_sameSlotOff hτ lo rail h

/-- **A merged value whose slots are those of a value off the rails, both following the same lifts, has the data of
the value off the summed letters** (Lemmas 14.36 and 14.37): the reduction of the comparison to the slots,
the rails being summed at every lift and the lifts running inside the references of both values. -/
theorem railKey_data_of_slots (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (Q P₀ : DecoProgram)
    (σM σW : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H) (rail : Letter → Bool)
    (q : Fin RT.letters → Bool) (hrs : ∀ (m : H) (x : Letter), rail x = true → q (T.lo m (lo x)) = true)
    (hslots : List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) (CutGraph.slotDataM hτ pv Q σM)
      (CutGraph.slotDataM hτ pv P₀ σW))
    (hfM : SelLiftsFollow T lo Q σM ls) (hfW : SelLiftsFollow T lo P₀ σW ls) :
    List.Forall₂ (SameDatum hτ (loT := loT))
      ((selDataM hτ pv lo tl Q σM ls).filter fun d => !q (d.letter loT))
      ((selDataM hτ pv lo tl P₀ σW ls).filter fun d => !q (d.letter loT)) :=
  CutGraph.forall₂_sameDatum_filter_of_slots hτ pv lo tl hlo hmate hdual rail q (fun x _ hx u => hrs u x.1.1 hx)
    hslots (by
      rw [CutGraph.usedLifts_of_runLiftsIn T lo Q σM ls (runLiftsIn_of_selLiftsFollow T lo Q σM ls hfM),
        CutGraph.usedLifts_of_runLiftsIn T lo P₀ σW ls (runLiftsIn_of_selLiftsFollow T lo P₀ σW ls hfW),
        decoSelLetters_eq_of_slotsOff hτ pv lo rail hslots])

end Slots

end SymPlGH.Record.Direct
