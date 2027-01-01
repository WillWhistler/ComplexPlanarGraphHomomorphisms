module

public import SymPlGH.Even.Direct.TD.TDOracleMerge
public import SymPlGH.Even.Direct.Cut.CutRunTyping

/-!
# The data of the letters of two values compared slot by slot

Lemmas 14.23 and 14.37 (the position of a letter is the slot image of its start
under the product of the decorations on its path), at the typed datum of Lemmas 13.25 and 14.37.

The data of the selected letters of a value with members in `G ⋊ H`, read at the lifts of its letters (`selDataM`), are
its slots typed at the lifts the reading uses (`map_datumKey_selDataM`): the slots of a value (`slotDataM`) are its
letters with their labels and the values of their members times their decorations, and its explicit letters; the lifts
used (`usedLifts`) run inside a reference from the lift of its first letter, and are the lifts of the letters at an
explicit word. So two values whose slots carry the same datum letters, labels and values (`SameSlot`), read at the same
lifts, have data reading the same selected letters (`forall₂_sameDatum_of_slots`). The lifts used are the lifts of the
letters when the lifts run inside the references (`usedLifts_of_runLiftsIn`), and two references with the same letters
use the same lifts (`usedLifts_ref_congr`). Off a set of letters containing the rails: two values whose slots agree
off the rails (`SameSlotOff`), read at the same lifts, have data reading the same selected letters off the set
(`forall₂_sameDatum_filter_of_slots`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

/-! ## The lifts at which the letters are read -/

section Lifts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (P : DecoProgram)

/-- **The lifts at which the letters of a value are read** (as `selDataM`): inside a reference the lifts running from
the lift of its first letter, at an explicit word the lifts of its letters; the second part of a concatenation at the
lifts after the letters of the first; none at a repeated reference. -/
def usedLifts {M : Type} : DecoSel R₀ M → List H → List H
  | .lit s, ls => (List.range s.length).map fun k => ls.getD k 1
  | .ref j _ b, ls => (List.range (decoWordAt P j b).length).map fun k =>
      wordPerm T.σ ((((decoWordAt P j b).map Prod.fst).map lo).take k) * refLiftL P j b ls
  | .cat x y, ls => usedLifts x ls ++ usedLifts y (ls.drop (decoSelLetters lo P x).length)
  | .dupRef _ _ _ _, _ => []

/-- There is one used lift per letter of the selection. -/
theorem length_usedLifts {M : Type} : ∀ (σ : DecoSel R₀ M) (ls : List H),
    (usedLifts T lo P σ ls).length = (decoSelLetters lo P σ).length
  | .lit s, _ => by simp [usedLifts, decoSelLetters]
  | .ref j _ b, _ => by simp [usedLifts, decoSelLetters]
  | .cat x y, ls => by
      simp only [usedLifts, decoSelLetters, List.length_append, length_usedLifts x, length_usedLifts y]
  | .dupRef _ _ _ _, _ => rfl

/-- **The lifts used are the lifts of the letters when the lifts run inside the references.** -/
theorem usedLifts_of_runLiftsIn {M : Type} : ∀ (σ : DecoSel R₀ M) (ls : List H), RunLiftsIn T lo P σ ls →
    usedLifts T lo P σ ls = (List.range (decoSelLetters lo P σ).length).map fun k => ls.getD k 1
  | .lit s, _, _ => by simp [usedLifts, decoSelLetters]
  | .ref j _ b, ls, h => by
      simp only [usedLifts, decoSelLetters, List.length_map]
      refine List.map_congr_left fun k hk => ?_
      rw [List.mem_range] at hk
      exact (h k hk).symm
  | .cat x y, ls, h => by
      rw [usedLifts, usedLifts_of_runLiftsIn x ls h.1, usedLifts_of_runLiftsIn y _ h.2]
      simp only [decoSelLetters, List.length_append, List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_drop]
  | .dupRef _ _ _ _, _, _ => by simp [usedLifts, decoSelLetters]

end Lifts

/-! ## The slots of a value -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  {loT : Letter → Fin RT.letters}

/-- **A slot of a letter of a value**: a letter with its label and the value of its member times its decorations, or
an explicit selected letter. -/
abbrev SlotDatum := ((Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) ⊕
  (Σ a : Fin R₀.letters, Fin (R₀.readerCount a))

/-- **The slots of a value** over a decorated program, letter by letter: at a reference every letter of its port with
its label and the value of the member times its decorations, outermost first; at an explicit word its letters; the
parts of a concatenation in order; nothing at a repeated reference. -/
def slotDataM (P : DecoProgram) : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → List (SlotDatum hτ)
  | .lit s => s.map Sum.inr
  | .ref j x b => (decoWordAt P j b).map fun t => .inl (t.erase, x * decoPairU hτ.act hτ.mul pv t)
  | .cat x y => slotDataM P x ++ slotDataM P y
  | .dupRef _ _ _ _ => []

/-- **Two slots are the same slot**: one datum letter, one label and values with one list on the global slots, or one
explicit letter. -/
def SameSlot : SlotDatum hτ → SlotDatum hτ → Prop
  | .inl d, .inl d' => lo d.1.1 = lo d'.1.1 ∧ d.1.2 = d'.1.2 ∧ listHom hτ.act hτ.mul d.2 = listHom hτ.act hτ.mul d'.2
  | .inr x, .inr x' => x = x'
  | _, _ => False

omit [Fintype H] in
/-- There is one slot datum per letter of the selection. -/
theorem length_slotDataM (P : DecoProgram) : ∀ σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H),
    (slotDataM hτ pv P σ).length = (decoSelLetters lo P σ).length
  | .lit s => by simp [slotDataM, decoSelLetters]
  | .ref j x b => by simp [slotDataM, decoSelLetters]
  | .cat x y => by
      simp only [slotDataM, decoSelLetters, List.length_append, length_slotDataM P x, length_slotDataM P y]
  | .dupRef _ _ _ _ => rfl

variable (loT) in
/-- The key of a datum: its typed letter, its label and the list of its value, or its explicit letter. -/
def datumKey : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H) →
    ((Fin RT.letters × (ℕ × ℕ)) × Equiv.Perm (Σ s, Fin (RT.slots s))) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a))
  | .inl d => .inl ((loT d.1.1, d.1.2.1), listHom hτ.act hτ.mul d.2)
  | .inr x => .inr x

/-- The key of a slot read at a lift: its letter typed at the lift, its label and the list of its value, or its
explicit letter typed at the lift. -/
def slotKey (l : H) : SlotDatum hτ →
    ((Fin RT.letters × (ℕ × ℕ)) × Equiv.Perm (Σ s, Fin (RT.slots s))) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a))
  | .inl d => .inl ((T.lo l (lo d.1.1), d.1.2), listHom hτ.act hτ.mul d.2)
  | .inr x => .inr ⟨T.lo l x.1, finCongr (hreaders l x.1).symm x.2⟩

omit [Fintype H] in
/-- Two data with one key read the same selected letter. -/
theorem sameDatum_of_datumKey {d d' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}
    (h : datumKey hτ loT d = datumKey hτ loT d') : SameDatum hτ (loT := loT) d d' := by
  cases d with
  | inl d =>
      cases d' with
      | inl d' =>
          simp only [datumKey, Sum.inl.injEq, Prod.mk.injEq] at h
          exact ⟨h.1.1, h.1.2, h.2⟩
      | inr _ => simp [datumKey] at h
  | inr x =>
      cases d' with
      | inl _ => simp [datumKey] at h
      | inr x' =>
          simp only [datumKey, Sum.inr.injEq] at h
          exact h

omit [Fintype H] in
/-- Explicit letters read at the lifts of their places. -/
theorem zipWith_slotKey_range : ∀ (f : ℕ → H) (s : SelWord R₀),
    List.zipWith (slotKey hτ lo) ((List.range s.length).map f) (s.map Sum.inr) =
      (s.mapIdx fun k x => (⟨T.lo (f k) x.1, finCongr (hreaders (f k) x.1).symm x.2⟩ :
        Σ a : Fin RT.letters, Fin (RT.readerCount a))).map Sum.inr
  | _, [] => rfl
  | f, x :: s => by
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons,
        List.zipWith_cons_cons, List.mapIdx_cons, List.map_cons, zipWith_slotKey_range (f ∘ Nat.succ) s]
      rfl

/-- **The data of a value are its slots typed at the lifts it is read at** (as `selDataM`, Lemmas 13.25 and 14.37). -/
theorem map_datumKey_selDataM (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
      (selDataM hτ pv lo tl P σ ls).map (datumKey hτ loT) =
        List.zipWith (slotKey hτ lo) (usedLifts T lo P σ ls) (slotDataM hτ pv P σ)
  | .lit s, ls => by
      simp only [selDataM, slotDataM, usedLifts, LiftedLetters.selWordL, List.map_map]
      rw [zipWith_slotKey_range hτ lo]
      rfl
  | .ref j x b, ls => by
      simp only [selDataM, slotDataM, usedLifts, segData, List.map_map]
      have hpairs := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j b (refLiftL P j b ls)
      have hfac : ((datumKey hτ loT) ∘ fun t => (Sum.inl (t, x * decoPair hτ pv P t) :
          LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))) =
          (fun p : (Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) =>
            (Sum.inl ((loT p.1.1, p.1.2), listHom hτ.act hτ.mul (x * p.2)) :
              ((Fin RT.letters × (ℕ × ℕ)) × Equiv.Perm (Σ s, Fin (RT.slots s))) ⊕
                (Σ a : Fin RT.letters, Fin (RT.readerCount a)))) ∘
            fun t => (DecoLetter.erase t, decoPair hτ pv P t) := by
        funext t
        rfl
      rw [hfac, ← List.map_map, hpairs, List.map_map]
      refine List.ext_getElem (by simp [length_typedDecoWordAt]) fun k h1 h2 => ?_
      simp only [List.length_map, length_typedDecoWordAt] at h1
      simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range, Function.comp_apply]
      rw [getElem_typedDecoWordAt (decoWordAt P j b) (refLiftL P j b ls) k h1]
      simp only [DecoLetter.erase, slotKey, hlo, decoPairU, List.map_take, List.map_map]
  | .cat x y, ls => by
      simp only [selDataM, slotDataM, usedLifts, List.map_append]
      rw [map_datumKey_selDataM hlo hmate hdual P x ls, map_datumKey_selDataM hlo hmate hdual P y _,
        List.zipWith_append (by rw [length_usedLifts, length_slotDataM hτ pv lo])]
  | .dupRef _ _ _ _, _ => rfl

/-- **Two slots are the same slot off the rails**: as `SameSlot`, except that at a letter on the rails only the datum
letters are compared. -/
def SameSlotOff (rail : Letter → Bool) : SlotDatum hτ → SlotDatum hτ → Prop
  | .inl d, .inl d' => lo d.1.1 = lo d'.1.1 ∧
      (rail d.1.1 = false → d.1.2 = d'.1.2 ∧ listHom hτ.act hτ.mul d.2 = listHom hτ.act hτ.mul d'.2)
  | .inr x, .inr x' => x = x'
  | _, _ => False

omit [Fintype H] in
/-- Equal slots are off-rail equal. -/
theorem sameSlotOff_of_sameSlot (rail : Letter → Bool) {s s' : SlotDatum hτ} (h : SameSlot hτ lo s s') :
    SameSlotOff hτ lo rail s s' := by
  cases s with
  | inl d =>
      cases s' with
      | inl d' => exact ⟨h.1, fun _ => h.2⟩
      | inr _ => exact h.elim
  | inr x =>
      cases s' with
      | inl _ => exact h.elim
      | inr _ => exact h

omit [Fintype H] in
/-- The letter of a datum is the letter of its key. -/
theorem letter_eq_keyLetter (d : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) :
    d.letter loT = (match datumKey hτ loT d with | .inl k => k.1.1 | .inr x => x.1) := by
  cases d <;> rfl

omit [Fintype H] in
/-- Data with the keys of slots that are the same off the rails, filtered off a set of letters containing the rails at
the slots, read the same selected letters, pair by pair. -/
theorem forall₂_filter_of_keys (rail : Letter → Bool) (q : Fin RT.letters → Bool) :
    ∀ {S S' : List (SlotDatum hτ)}, List.Forall₂ (SameSlotOff hτ lo rail) S S' →
      (∀ x, Sum.inl x ∈ S → rail x.1.1 = true → ∀ u : H, q (T.lo u (lo x.1.1)) = true) →
      ∀ (U : List H) (D D' : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))),
        D.map (datumKey hτ loT) = List.zipWith (slotKey hτ lo) U S →
        D'.map (datumKey hτ loT) = List.zipWith (slotKey hτ lo) U S' →
        List.Forall₂ (SameDatum hτ (loT := loT)) (D.filter fun d => !q (d.letter loT))
          (D'.filter fun d => !q (d.letter loT)) := by
  intro S S' hS
  induction hS with
  | nil =>
      intro _ U D D' hD hD'
      simp only [List.zipWith_nil_right, List.map_eq_nil_iff] at hD hD'
      subst hD hD'
      exact List.Forall₂.nil
  | @cons s s' S S' hs _ ih =>
      intro hq U D D' hD hD'
      cases U with
      | nil =>
          simp only [List.zipWith_nil_left, List.map_eq_nil_iff] at hD hD'
          subst hD hD'
          exact List.Forall₂.nil
      | cons u U =>
          rcases D with _ | ⟨d, D⟩
          · simp at hD
          rcases D' with _ | ⟨d', D'⟩
          · simp at hD'
          simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq] at hD hD'
          have hq' : ∀ x, Sum.inl x ∈ S → rail x.1.1 = true → ∀ u : H, q (T.lo u (lo x.1.1)) = true :=
            fun x hx => hq x (List.mem_cons_of_mem _ hx)
          have ihD := ih hq' U D D' hD.2 hD'.2
          have hlet : d.letter loT = d'.letter loT := by
            rw [letter_eq_keyLetter hτ d, letter_eq_keyLetter hτ d', hD.1, hD'.1]
            cases s with
            | inl x =>
                cases s' with
                | inl x' => simp only [slotKey, hs.1]
                | inr _ => exact hs.elim
            | inr x =>
                cases s' with
                | inl _ => exact hs.elim
                | inr x' =>
                    have hx : x = x' := hs
                    rw [hx]
          by_cases hqd : q (d.letter loT) = true
          · have hqd' : q (d'.letter loT) = true := by rw [← hlet]; exact hqd
            simp only [List.filter_cons, hqd, hqd', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ihD
          · have hqd0 : q (d.letter loT) = false := by simpa using hqd
            have hqd' : q (d'.letter loT) = false := by rw [← hlet]; exact hqd0
            simp only [List.filter_cons, hqd0, hqd', Bool.not_false, ↓reduceIte]
            refine List.Forall₂.cons ?_ ihD
            apply sameDatum_of_datumKey hτ
            rw [hD.1, hD'.1]
            cases s with
            | inl x =>
                cases s' with
                | inl x' =>
                    have hrail : rail x.1.1 = false := by
                      by_contra hr
                      have hr' : rail x.1.1 = true := by simpa using hr
                      have h1 := hq x List.mem_cons_self hr' u
                      have h2 : d.letter loT = T.lo u (lo x.1.1) := by
                        rw [letter_eq_keyLetter hτ d, hD.1]
                        rfl
                      rw [h2, h1] at hqd0
                      exact absurd hqd0 (by decide)
                    obtain ⟨h2, h3⟩ := hs.2 hrail
                    simp only [slotKey, hs.1, h2, h3]
                | inr _ => exact hs.elim
            | inr x =>
                cases s' with
                | inl _ => exact hs.elim
                | inr x' =>
                    have hx : x = x' := hs
                    rw [hx]

/-- **Two values whose slots are the same off the rails, read at the same lifts, have data reading the same selected
letters off any set of letters containing the rails at the slots** (Lemma 14.37): the reduction of the
comparison of two values at the typed datum to their slots. -/
theorem forall₂_sameDatum_filter_of_slots (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {Q P : DecoProgram}
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls ls' : List H} (rail : Letter → Bool)
    (q : Fin RT.letters → Bool)
    (hq : ∀ x, Sum.inl x ∈ slotDataM hτ pv Q σ → rail x.1.1 = true → ∀ u : H, q (T.lo u (lo x.1.1)) = true)
    (hslots : List.Forall₂ (SameSlotOff hτ lo rail) (slotDataM hτ pv Q σ) (slotDataM hτ pv P σ'))
    (hlifts : usedLifts T lo Q σ ls = usedLifts T lo P σ' ls') :
    List.Forall₂ (SameDatum hτ (loT := loT)) ((selDataM hτ pv lo tl Q σ ls).filter fun d => !q (d.letter loT))
      ((selDataM hτ pv lo tl P σ' ls').filter fun d => !q (d.letter loT)) :=
  forall₂_filter_of_keys hτ lo rail q hslots hq (usedLifts T lo P σ' ls') _ _
    (by rw [map_datumKey_selDataM hτ pv lo tl hlo hmate hdual Q σ ls, hlifts])
    (map_datumKey_selDataM hτ pv lo tl hlo hmate hdual P σ' ls')

/-- **Two values whose slots are the same, read at the same lifts, have data reading the same selected letters**
(Lemma 14.37): the instance of `forall₂_sameDatum_filter_of_slots` without rails. -/
theorem forall₂_sameDatum_of_slots (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) {Q P : DecoProgram}
    {σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} {ls ls' : List H}
    (hslots : List.Forall₂ (SameSlot hτ lo) (slotDataM hτ pv Q σ) (slotDataM hτ pv P σ'))
    (hlifts : usedLifts T lo Q σ ls = usedLifts T lo P σ' ls') :
    List.Forall₂ (SameDatum hτ (loT := loT)) (selDataM hτ pv lo tl Q σ ls) (selDataM hτ pv lo tl P σ' ls') := by
  have h := forall₂_sameDatum_filter_of_slots hτ pv lo tl hlo hmate hdual (fun _ => false) (fun _ => false)
    (fun _ _ h => absurd h (by decide)) (hslots.imp fun _ _ hs => sameSlotOff_of_sameSlot hτ lo _ hs) hlifts
  simpa using h

end Slots

end CutGraph

end SymPlGH.Record.Direct
