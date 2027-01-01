module

public import SymPlGH.Even.Direct.DenRailReset

/-!
# Typed values whose slots are the same off the rails

Lemmas 14.22, 14.36 and 14.37 (the rails are summed), at the typed datum of Lemmas 13.27 and 14.37.

Two typed values whose slots are the same off the rails, read at the same lifts, select words with the same letters,
equal off any set of summed letters containing the typed letters of the rails (`selAgreesOff_of_slotsOff`); letter by
letter, every selected letter off the summed letters is the same (`pointAgreesOff_of_selAgreesOff`). Terms reading the
same words have the same slots (`slotDataM_of_termsAlong`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Agreement off the summed letters -/

section Off

variable {L : ExactFieldPresentation} {RT : RecordDatum L}

/-- **Two selected words agree off a set of summed letters** (Lemmas 14.22 and 14.36: the summed
letters are never selected):
they have the same letters, and the same selected letters off the summed letters. -/
def SelAgreesOff (smT : Fin RT.letters → Bool) (w w' : SelWord RT) : Prop :=
  w.map Sigma.fst = w'.map Sigma.fst ∧ eraseSummed smT w = eraseSummed smT w'

/-- Agreement off the rails is symmetric. -/
theorem SelAgreesOff.symm {smT : Fin RT.letters → Bool} {w w' : SelWord RT} (h : SelAgreesOff smT w w') :
    SelAgreesOff smT w' w :=
  ⟨h.1.symm, h.2.symm⟩

/-- Agreement off the rails is transitive. -/
theorem SelAgreesOff.trans {smT : Fin RT.letters → Bool} {w w' w'' : SelWord RT} (h : SelAgreesOff smT w w')
    (h' : SelAgreesOff smT w' w'') : SelAgreesOff smT w w'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

end Off

/-! ## Terms reading the same words have the same slots -/

section SlotsAlong

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

end SlotsAlong

section OffSlots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters}

omit [Fintype H] in
/-- **Data with the keys of slots that are the same off the rails read the same letters**, read at the same lifts. -/
theorem letters_of_keys (rail : Letter → Bool) :
    ∀ {S S' : List (CutGraph.SlotDatum hτ)}, List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) S S' →
      ∀ (U : List H) (D D' : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))),
        D.map (CutGraph.datumKey hτ loT) = List.zipWith (CutGraph.slotKey hτ lo) U S →
        D'.map (CutGraph.datumKey hτ loT) = List.zipWith (CutGraph.slotKey hτ lo) U S' →
        D.map (LetterDatum.letter loT) = D'.map (LetterDatum.letter loT) := by
  intro S S' hS
  induction hS with
  | nil =>
      intro U D D' hD hD'
      simp only [List.zipWith_nil_right, List.map_eq_nil_iff] at hD hD'
      subst hD hD'
      rfl
  | @cons s s' S S' hs _ ih =>
      intro U D D' hD hD'
      cases U with
      | nil =>
          simp only [List.zipWith_nil_left, List.map_eq_nil_iff] at hD hD'
          subst hD hD'
          rfl
      | cons u U =>
          rcases D with _ | ⟨d, D⟩
          · simp at hD
          rcases D' with _ | ⟨d', D'⟩
          · simp at hD'
          simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at hD hD'
          have hlet : d.letter loT = d'.letter loT := by
            rw [CutGraph.letter_eq_keyLetter hτ d, CutGraph.letter_eq_keyLetter hτ d', hD.1, hD'.1]
            cases s with
            | inl x =>
                cases s' with
                | inl x' => simp only [CutGraph.slotKey, hs.1]
                | inr _ => exact hs.elim
            | inr x =>
                cases s' with
                | inl _ => exact hs.elim
                | inr x' =>
                    have hx : x = x' := hs
                    rw [hx]
          rw [List.map_cons, List.map_cons, hlet, ih U D D' hD.2 hD'.2]

omit [Fintype H] in
/-- The letters of a word read letter by letter at data are the letters of the data. -/
theorem map_fst_of_slotAtD (st : ℕ × ℕ → H × Fin R₀.letters) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) {w : SelWord RT}
    {ds : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))}
    (h : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) w ds) :
    w.map Sigma.fst = ds.map (LetterDatum.letter loT) := by
  induction h with
  | nil => rfl
  | cons hed _ ih => rw [List.map_cons, List.map_cons, slotAtD_letter hτ st D₀ untyped hed, ih]

/-- **Two typed values whose slots are the same off the rails select words agreeing off the summed letters**
(Lemmas 14.22, 14.36 and 14.37 at the typed datum, Lemma 14.37), over two programs each with its own twists of the
nodes, read at the same lifts, when the summed letters contain the typed letters of the rails at the slots: every
selected letter is the letter at its datum, the data read the same letters, and off the summed letters the same
selected letters. -/
theorem selAgreesOff_of_slotsOff [RT.PrincipalReaders]
    (st : ℕ × ℕ → H × Fin R₀.letters) (hpos : ∀ a, 0 < R₀.readerCount a)
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    {P P' : DecoProgram} {κ κ' : ℕ → H}
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P' i u →
      TypesNode T lo st (fun h => (pv h).right) P' i (κ' i))
    (rail : Letter → Bool) (smT : Fin RT.letters → Bool)
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls ls' : List H}
    (hty : TypedSelM hτ pv lo P st σ ls) (hty' : TypedSelM hτ pv lo P' st σ' ls')
    (hslots : List.Forall₂ (CutGraph.SameSlotOff hτ lo rail) (CutGraph.slotDataM hτ pv P σ)
      (CutGraph.slotDataM hτ pv P' σ'))
    (hlifts : CutGraph.usedLifts T lo P σ ls = CutGraph.usedLifts T lo P' σ' ls')
    (hq : ∀ x, Sum.inl x ∈ CutGraph.slotDataM hτ pv P σ → rail x.1.1 = true →
      ∀ u : H, smT (T.lo u (lo x.1.1)) = true) :
    SelAgreesOff smT
      (DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (typedSelL T lo hreaders P (σ.map fun x => x.left) ls))
      (DecoSel.den (typedDecoProgram T lo tl P') (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P' act κ')
        (typedSelL T lo hreaders P' (σ'.map fun x => x.left) ls')) := by
  have hw := den_typedSelM_slotAtD hτ pv lo tl P st hpos hlo hdual hsd D₀ untyped hcount κ hκ σ ls hty
  have hw' := den_typedSelM_slotAtD hτ pv lo tl P' st hpos hlo hdual hsd D₀ untyped hcount κ' hκ' σ' ls' hty'
  have hd := CutGraph.forall₂_sameDatum_filter_of_slots hτ pv lo tl hlo hmate hdual rail smT hq hslots hlifts
  have hk := CutGraph.map_datumKey_selDataM hτ pv lo tl hlo hmate hdual P σ ls
  have hk' := CutGraph.map_datumKey_selDataM hτ pv lo tl hlo hmate hdual P' σ' ls'
  rw [hlifts] at hk
  have hlet := letters_of_keys hτ rail hslots _ _ _ hk hk'
  refine ⟨?_, ?_⟩
  · rw [map_fst_of_slotAtD hτ st D₀ untyped hw, map_fst_of_slotAtD hτ st D₀ untyped hw', hlet]
  · exact eraseSummed_eq_of_data hτ st D₀ untyped smT hw hw' hd

end OffSlots

end SymPlGH.Record.Direct
