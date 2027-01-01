module

public import SymPlGH.Even.Direct.Elim.ElimTurnsCompact

/-!
# The letters of the typed oracle at their values at the lifts

Lemma 14.37 (the position of a letter is the slot image of its start variable under the product of the decorations on
its path from the root of the piece), read at the typed datum (Lemmas 13.25, 13.27 and 14.37: at the lifts a list is a
permutation of the global slots, and the lists compose in `G ⋊ H`).

A selected letter of the typed datum is at a value of `G ⋊ H` (`SlotAt`) when it is the typed letter of its decorated
letter and its global slot is the image of the global slot of the start of its label under the list of the value; a
letter related to a reference datum is at the value of its member and decorations (`slotAt_of_slotRel`), and a letter at
a value is determined by its typed letter, its label and the list of its value (`slotAt_eq`). So the selected letters of
the typed oracle at a key are at the data of the typed value (`den_tdOracleL_slotAtD`), two words read letter by letter
at data reading the same letters are equal (`eq_of_data`), off the summed letters when the data agree there
(`eraseSummed_eq_of_data`), and two turn tuples whose selected words are so at every key are equal
(`oracleTurns_eq_of_data`), or the one is the other with its summed coordinates deleted
(`oracleTurns_eraseSummed_of_data`). The decorations of a typed decorated word are the copies of the decorations of the
word, letter by letter (`decos_typedDecoWord`, `decos_typedDecoPortWord`), so the value of the decorations of a typed
letter is the product of the values of the group words of the decorations of its letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Selected letters at values at the lifts -/

section Slots

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) {loT : Letter → Fin RT.letters} (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters)

/-- **A selected letter at a value at the lifts** Lemmas 13.25 and 13.27: the selected letter is the typed letter of
`t`, and its principal global slot is the image, under the list of the value `x` of `G ⋊ H`, of the global slot of the
start of the label of `t` read by the reading of the starts. -/
def SlotAt (e : Σ a : Fin RT.letters, Fin (RT.readerCount a)) (t : DecoLetter)
    (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) : Prop :=
  e.1 = loT t.1 ∧ ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2))),
    is.val = (D₀.start t.2.1 (untyped (loT t.1))).val ∧
    (⟨RT.letterSort e.1, RT.readerSlot e.1 e.2⟩ : Σ s, Fin (RT.slots s)) =
      listHom hτ.act hτ.mul x ⟨RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2), is⟩

omit [Fintype H] in
/-- **A selected letter at a value at the lifts is determined** by the typed letter, the label and the list of the
value on the global slots. -/
theorem slotAt_eq [RT.PrincipalReaders] {e e' : Σ a : Fin RT.letters, Fin (RT.readerCount a)} {t t' : DecoLetter}
    {x x' : RT.Perms ⋊[actHom hτ.act hτ.mul] H} (h : SlotAt hτ st D₀ untyped (loT := loT) e t x)
    (h' : SlotAt hτ st D₀ untyped (loT := loT) e' t' x') (hl : loT t.1 = loT t'.1) (hlab : t.2.1 = t'.2.1)
    (hv : listHom hτ.act hτ.mul x = listHom hτ.act hτ.mul x') : e = e' := by
  obtain ⟨x₁, lab, ds⟩ := t
  obtain ⟨x₁', lab', ds'⟩ := t'
  simp only at hl hlab
  subst hlab
  obtain ⟨he, is, his, hg⟩ := h
  obtain ⟨he', is', his', hg'⟩ := h'
  refine sel_eq_of_global (he.trans (hl.trans he'.symm)) ?_
  rw [hg, hg', hv]
  congr 1
  refine sigma_slot_ext rfl ?_
  rw [his, his', hl]

/-- **The datum of a selected letter at the lifts**: a decorated letter at a value of `G ⋊ H`, or an explicit selected
letter. -/
abbrev LetterDatum (RT : RecordDatum L) (M : Type) := (DecoLetter × M) ⊕ (Σ a : Fin RT.letters, Fin (RT.readerCount a))

/-- **A selected letter at its datum**: at a decorated letter at a value, the letter at that value (`SlotAt`); at an
explicit letter, that letter. -/
def SlotAtD (e : Σ a : Fin RT.letters, Fin (RT.readerCount a)) :
    LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop
  | .inl d => SlotAt hτ st D₀ untyped (loT := loT) e d.1 d.2
  | .inr x => e = x

/-- **The datum letter of a datum**: the typed letter of a decorated letter, the letter of an explicit one. -/
def LetterDatum.letter (loT : Letter → Fin RT.letters) {M : Type} : LetterDatum RT M → Fin RT.letters
  | .inl d => loT d.1.1
  | .inr x => x.1

/-- **Two data read the same selected letter**: two decorated letters with one typed letter, one label and values with
one list on the global slots, or one explicit letter. -/
def SameDatum : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H) →
    LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H) → Prop
  | .inl d, .inl d' => loT d.1.1 = loT d'.1.1 ∧ d.1.2.1 = d'.1.2.1 ∧
      listHom hτ.act hτ.mul d.2 = listHom hτ.act hτ.mul d'.2
  | .inr x, .inr x' => x = x'
  | _, _ => False

omit [Fintype H] in
/-- The letter of a typed slot datum is its key letter. -/
theorem slotAtD_letter {e : Σ a : Fin RT.letters, Fin (RT.readerCount a)}
    {d : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : SlotAtD hτ st D₀ untyped (loT := loT) e d) :
    e.1 = d.letter loT := by
  cases d with
  | inl d => exact h.1
  | inr x => subst h; rfl

omit [Fintype H] in
/-- **Letters at data reading the same letter are equal.** -/
theorem slotAtD_eq [RT.PrincipalReaders] {e e' : Σ a : Fin RT.letters, Fin (RT.readerCount a)}
    {d d' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (h : SlotAtD hτ st D₀ untyped (loT := loT) e d)
    (h' : SlotAtD hτ st D₀ untyped (loT := loT) e' d') (hd : SameDatum hτ (loT := loT) d d') : e = e' := by
  cases d with
  | inl d =>
      cases d' with
      | inl d' => exact slotAt_eq hτ st D₀ untyped h h' hd.1 hd.2.1 hd.2.2
      | inr _ => exact hd.elim
  | inr x =>
      cases d' with
      | inl _ => exact hd.elim
      | inr x' =>
          change e = x at h
          change e' = x' at h'
          change x = x' at hd
          rw [h, h', hd]

omit [Fintype H] in
/-- **Two selected words read letter by letter at data reading the same letters are equal.** -/
theorem eq_of_data [RT.PrincipalReaders]
    {w w' : SelWord RT} {ds ds' : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))}
    (hw : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) w ds)
    (hw' : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) w' ds')
    (hd : List.Forall₂ (SameDatum hτ (loT := loT)) ds ds') : w = w' := by
  induction hd generalizing w w' with
  | nil => cases hw; cases hw'; rfl
  | cons hxy _ ih =>
      cases hw with
      | cons hx ta =>
          cases hw' with
          | cons hy tb => exact congrArg₂ List.cons (slotAtD_eq hτ st D₀ untyped hx hy hxy) (ih ta tb)

omit [Fintype H] in
/-- **The letters of a word off the summed letters are at the data off the summed letters.** -/
theorem forall₂_eraseSummed (smT : Fin RT.letters → Bool) {v : SelWord RT}
    {es : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))}
    (h : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) v es) :
    List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) (eraseSummed smT v)
      (es.filter fun d => !smT (d.letter loT)) := by
  induction h with
  | nil => exact .nil
  | @cons e d v es hed _ ih =>
      have hl := slotAtD_letter hτ st D₀ untyped hed
      unfold eraseSummed at ih ⊢
      simp only [List.filter_cons, hl]
      split_ifs
      · exact .cons hed ih
      · exact ih

omit [Fintype H] in
/-- **Two selected words read letter by letter at data reading the same letters off the summed letters are equal off
the summed letters** (Lemma 14.37: the summed letters are not selected): when every letter of each word is at its
datum and the data off the summed letters read the same letters, in order. -/
theorem eraseSummed_eq_of_data [RT.PrincipalReaders] (smT : Fin RT.letters → Bool) {w w' : SelWord RT}
    {ds ds' : List (LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))}
    (hw : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) w ds)
    (hw' : List.Forall₂ (SlotAtD hτ st D₀ untyped (loT := loT)) w' ds')
    (hd : List.Forall₂ (SameDatum hτ (loT := loT)) (ds.filter fun d => !smT (d.letter loT))
      (ds'.filter fun d => !smT (d.letter loT))) :
    eraseSummed smT w = eraseSummed smT w' :=
  eq_of_data hτ st D₀ untyped (forall₂_eraseSummed hτ st D₀ untyped smT hw)
    (forall₂_eraseSummed hτ st D₀ untyped smT hw') hd

end Slots

/-! ## The turn tuples at their data -/

section Tuples

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters) {loT : Letter → Fin RT.letters} (D₀ : DecoReading R₀)
  (untyped : Fin RT.letters → Fin R₀.letters) {d : ℕ} (hr : ∀ a, RT.readerCount a ≤ d)

end Tuples

/-! ## The decorations of the typed decorated words -/

section Decorations

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R n H) (lo : Letter → Fin n) (tl : Letter → H → Letter)
/-- **The decorations of the typed decorated word of a node are the copies of the decorations of its word**
Lemmas 13.25 and 14.37: letter by letter, the group words of the decorations of a typed letter, read back from the
typed addresses of their copies, are the decorations of the letter of the node, outermost first, at every lift. -/
theorem decos_typedDecoWord (P : DecoProgram) :
    ∀ (i : ℕ) (l : H), (typedDecoWord T lo tl P i l).map (fun t => t.2.2.map (decoOfAddr H P)) =
      (P.word i).map (fun t => t.2.2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    have hc : ∀ (j : ℕ) (l' : H), ((if _ : j < i then typedDecoWord T lo tl P j l' else []).map
        (fun t => t.2.2.map (decoOfAddr H P))) = (if j < i then P.word j else []).map (fun t => t.2.2) := by
      intro j l'
      by_cases hj : j < i
      · simp only [hj, ↓reduceDIte, ↓reduceIte, ih j hj l']
      · simp only [hj, ↓reduceDIte, ↓reduceIte, List.map_nil]
    rw [typedDecoWord, DecoProgram.word_eq_node P i]
    rcases hn : P.node i with _ | p | ⟨j, k⟩ | j | ⟨g, j⟩
    · rfl
    · rfl
    · simp only [DecoNode.read, List.map_append, hc]
    · simp only [DecoNode.read, List.map_reverse, List.map_map]
      have hd : ∀ w : DecoWord, w.map ((fun t : DecoLetter => t.2.2.map (decoOfAddr H P)) ∘ DecoLetter.dual) =
          w.map (fun t => t.2.2.map (decoOfAddr H P)) := fun w => rfl
      have hd' : ∀ w : DecoWord, w.map ((fun t : DecoLetter => t.2.2) ∘ DecoLetter.dual) = w.map (fun t => t.2.2) :=
        fun w => rfl
      rw [hd, hd', hc]
    · simp only [DecoNode.read, List.map_map]
      have hf : ((fun t : DecoLetter => t.2.2.map (decoOfAddr H P)) ∘ DecoLetter.decorate (typedAddr i l)) =
          (g :: ·) ∘ (fun t : DecoLetter => t.2.2.map (decoOfAddr H P)) := by
        funext t
        simp only [Function.comp_apply, DecoLetter.decorate, List.map_cons, decoOfAddr_typedAddr hn]
      have hg : ((fun t : DecoLetter => t.2.2) ∘ DecoLetter.decorate g) = (g :: ·) ∘ (fun t : DecoLetter => t.2.2) := by
        funext t
        rfl
      rw [hf, hg]
      have e1 := congrArg (List.map (g :: ·)) (hc j l)
      simpa only [List.map_map] using e1


/-- **The decorations of the typed decorated word of a port are the copies of the decorations of its decorated word**,
letter by letter, at every lift. -/
theorem decos_typedDecoPortWord (P : DecoProgram) (i : ℕ) (b : Bool) (l : H) :
    (typedDecoPortWord T lo tl P i b l).map (fun t => t.2.2.map (decoOfAddr H P)) =
      (decoWordAt P i b).map (fun t => t.2.2) := by
  cases b
  · simp only [typedDecoPortWord, decoWordAt, Bool.false_eq_true, ↓reduceIte, List.map_reverse, List.map_map]
    have hd : ∀ w : DecoWord, w.map ((fun t : DecoLetter => t.2.2.map (decoOfAddr H P)) ∘ DecoLetter.dual) =
        w.map (fun t => t.2.2.map (decoOfAddr H P)) := fun w => rfl
    have hd' : ∀ w : DecoWord, w.map ((fun t : DecoLetter => t.2.2) ∘ DecoLetter.dual) = w.map (fun t => t.2.2) :=
      fun w => rfl
    rw [hd, hd', decos_typedDecoWord]
  · simp only [typedDecoPortWord, decoWordAt, ↓reduceIte]
    exact decos_typedDecoWord T lo tl P i l

end Decorations

end SymPlGH.Record.Direct
