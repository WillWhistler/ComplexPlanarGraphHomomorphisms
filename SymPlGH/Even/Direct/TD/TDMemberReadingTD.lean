module

public import SymPlGH.Even.Direct.MemberReading
public import SymPlGH.Even.Direct.TD.TDKeyPairs
public import SymPlGH.Even.Direct.TD.TDMemberRead

/-!
# The reading of the members at the typed datum

Lemmas 14.24, 14.34 and 14.37 (the lift is carried at each occurrence in the
recursion), at the typed datum. The members at the typed datum are pairs of a slot
permutation and a lift (`RT.Perms ⋊ H`, the twisted product of `TDKappa`). A decorated letter of the program, read at
its running lift under a member, is the typed letter at that lift read under the slot permutation of the member times
the values in `G ⋊ H` of its decorations (`tdMemberReading`): the decorations are read as pairs, so a member that
multiplies labels of several twists reads their twisted product. The labels of the typed datum are the members of lift
`1`, and multiplying one into a member moves the slot it reads; the letter read does not depend on the member
(`letterFree_tdMemberReading`); a letter and its dual return to the lift before them (`stepDual_tdMemberReading`) and
read one slot (`dualLaw_tdMemberReading`); two members of one lift cancel (`sel_cancel_tdMemberReading`). At a key
typed by the product of the lift and the twist of the member, the word of a reference read along its running lifts is
the selected word of the reference to the typed copy of its port at the lift (`readWord_memberRef`), the decorations of
the typed copy being read at the twist of the key (`typesPort_decos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Read

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (DT : DecoReading RT)
  {act : H → RT.Perms → RT.Perms} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hact : ∀ t g, τ t * RT.slotSigma g = RT.slotSigma (act t g) * τ t) (hmul : ∀ t u, τ (t * u) = τ t * τ u)
  (pv : ℕ → RT.Perms ⋊[actHom hact hmul] H)

/-- **The value in `G ⋊ H` of the decorations of a decorated letter of the program**: the product of the values of
their group words, outermost first. -/
def decoPairU (t : DecoLetter) : RT.Perms ⋊[actHom hact hmul] H :=
  (t.2.2.map pv).prod

/-- **The reading of the members at the typed datum** (Lemmas 14.24, 14.34 and 14.37): the members in `RT.Perms ⋊ H`; a
decorated letter read at a lift under a member is the typed letter at the lift read under the slot permutation of the
member times the values of its decorations; the labels are the members `(g, 1)`. -/
def tdMemberReading : MemberReading R₀ RT where
  M := RT.Perms ⋊[actHom hact hmul] H
  ι := SemidirectProduct.inl
  Lift := H
  lo := lo
  step := fun l a => T.σ a * l
  sel := fun l x t => DT.selOf (x * decoPairU hact hmul pv t).left (tl t.1 l, (t.2.1, []))
  selLit := fun l s => ⟨T.lo l s.1, Fin.cast (hreaders l s.1).symm s.2⟩
  letter := fun l _ a => DT.lo (tl a l)
  sel_fst := fun _ _ _ => rfl
  sel_ι_mul := fun l g x t => by
    show DT.selOf (SemidirectProduct.inl g * x * decoPairU hact hmul pv t).left (tl t.1 l, (t.2.1, [])) = _
    rw [mul_assoc, SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one,
      MulAut.one_apply]
    unfold DecoReading.selOf
    rw [mul_assoc, RecordDatum.readerAct_mul]

/-- **The dual step law at the typed datum**: a letter and its dual return to the lift before them, the permutation of
a dual letter being the inverse. -/
theorem stepDual_tdMemberReading (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) :
    (tdMemberReading T lo tl hreaders DT hact hmul pv).StepDual := fun (l : H) (t : DecoLetter) => by
  show T.σ (lo (dualLetter t.1)) * (T.σ (lo t.1) * l) = l
  rw [hmate, inv_mul_cancel_left]

/-- **The dual law at the typed datum**: the dual of a letter, read at the lift after the letter, reads the slot of
the letter, when the typed dual letter has the sort and the starts of the typed letter. -/
theorem dualLaw_tdMemberReading [RT.PrincipalReaders]
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (DT.lo (dualLetter y)) = RT.letterSort (DT.lo y))
    (hstart : ∀ lab y, (DT.start lab (DT.lo (dualLetter y)) : ℕ) = DT.start lab (DT.lo y)) :
    (tdMemberReading T lo tl hreaders DT hact hmul pv).DualLaw :=
      fun (l : H) (x : RT.Perms ⋊[actHom hact hmul] H) (t : DecoLetter) => by
  show ((DT.selOf (x * decoPairU hact hmul pv t).left
      (tl (dualLetter t.1) (T.σ (lo t.1) * l), (t.2.1, []))).2 : ℕ) =
    (DT.selOf (x * decoPairU hact hmul pv t).left (tl t.1 l, (t.2.1, []))).2
  rw [hdual]
  unfold DecoReading.selOf
  dsimp only
  rw [RecordDatum.readerAct_val, RecordDatum.readerAct_val]
  exact val_perm_congr ((x * decoPairU hact hmul pv t).left * (([] : List ℕ).map DT.decoVal).prod)
    (hsd (tl t.1 l)) _ _ (by rw [RT.readerSlot_val, RT.readerSlot_val]; exact hstart t.2.1 (tl t.1 l))

/-- **A decorated word read at the typed datum** is its typed decorated word at the running lifts, every letter read
under the slot permutation of the member times the values of its decorations. -/
theorem readWord_tdMemberReading : ∀ (l : H) (x : RT.Perms ⋊[actHom hact hmul] H) (w : DecoWord),
    (tdMemberReading T lo tl hreaders DT hact hmul pv).readWord l x w =
      (typedDecoWordAt T lo tl w l).map fun u => DT.selOf (x * decoPairU hact hmul pv u).left (u.1, (u.2.1, []))
  | _, _, [] => rfl
  | l, x, t :: w => by
      show DT.selOf (x * decoPairU hact hmul pv t).left (tl t.1 l, (t.2.1, [])) ::
        (tdMemberReading T lo tl hreaders DT hact hmul pv).readWord (T.σ (lo t.1) * l) x w = _
      rw [readWord_tdMemberReading _ x w, typedDecoWordAt_cons, List.map_cons]
      rfl

end Read

/-! ## The reading at the typed keys -/

section Bridge

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)

/-- **The typed decorations of a typed node are the decorations of the node** (Lemma 13.25): the typed decorated word
of a node at a lift carries, letter for letter, the labels of the word of the node and the values in `G ⋊ H` of its
decorations. -/
theorem map_decoPair_typedDecoWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) :
    ∀ (i : ℕ) (l : H), (typedDecoWord T lo tl P i l).map (fun t => (DecoLetter.erase t, decoPair hτ pv P t)) =
      (typedDecoWordAt T lo tl (P.word i) l).map
        (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro l
    have hc : ∀ (j : ℕ) (l' : H),
        ((if j < i then typedDecoWord T lo tl P j l' else []).map
          (fun t => (DecoLetter.erase t, decoPair hτ pv P t))) =
        (typedDecoWordAt T lo tl (if j < i then P.word j else []) l').map
          (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) := by
      intro j l'
      by_cases hj : j < i
      · rw [ite_eq_left hj, ite_eq_left hj, ih j hj l']
      · rw [ite_eq_right hj, ite_eq_right hj]
        rfl
    have er : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map
        (fun t => (DecoLetter.erase t, decoPair hτ pv P t)) =
        (w.map (fun t => (DecoLetter.erase t, decoPair hτ pv P t))).reverse.map
          (fun p => (dualLabelled p.1, p.2)) := fun w => by
      simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
      rfl
    have eru : ∀ w : DecoWord, (w.reverse.map DecoLetter.dual).map
        (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) =
        (w.map (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u))).reverse.map
          (fun p => (dualLabelled p.1, p.2)) := fun w => by
      simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
      rfl
    rw [typedDecoWord, DecoProgram.word_eq_node P i]
    cases hn : P.node i with
    | empty => rfl
    | letter p => rfl
    | cat j k =>
        have hlift : wordPerm T.σ ((decoWordBefore P i j).map lo) =
            wordPerm T.σ (((if j < i then P.word j else []).map Prod.fst).map lo) := by
          unfold decoWordBefore
          split_ifs <;> rfl
        simp only [DecoNode.read, dite_eq_ite]
        rw [hlift, typedDecoWordAt_append, List.map_append, List.map_append, hc, hc]
    | dual j =>
        simp only [DecoNode.read, dite_eq_ite]
        rw [er, hc]
        by_cases hj : j < i
        · simp only [hj, ↓reduceIte]
          rw [← eru, dual_typedDecoWordAt hmate hdual, mul_inv_cancel_left]
        · simp only [hj, ↓reduceIte]
          rfl
    | deco g j =>
        simp only [DecoNode.read, dite_eq_ite]
        rw [typedDecoWordAt_decorate, List.map_map, List.map_map]
        have e₁ : ((fun t => (DecoLetter.erase t, decoPair hτ pv P t)) ∘ DecoLetter.decorate (typedAddr i l)) =
            (fun p => (p.1, pv g * p.2)) ∘ (fun t => (DecoLetter.erase t, decoPair hτ pv P t)) := by
          funext t
          simp only [Function.comp_apply, DecoLetter.erase_decorate, decoPair_decorate hτ pv hn l t]
        have e₂ : ((fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) ∘ DecoLetter.decorate g) =
            (fun p => (p.1, pv g * p.2)) ∘ (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) := by
          funext u
          simp only [Function.comp_apply, decoPairU, DecoLetter.decorate, List.map_cons, List.prod_cons]
          rfl
        rw [e₁, e₂, ← List.map_map, ← List.map_map, hc]

/-- **The typed decorations of a typed port are the decorations of the port**: the typed decorated word of a port at a
lift carries, letter for letter, the labels of the word of the port read at the running lifts and the values in
`G ⋊ H` of its decorations. -/
theorem map_decoPair_typedDecoPortWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram) (i : ℕ) (b : Bool)
    (l : H) :
    (typedDecoPortWord T lo tl P i b l).map (fun t => (DecoLetter.erase t, decoPair hτ pv P t)) =
      (typedDecoWordAt T lo tl (decoWordAt P i b) l).map
        (fun u => (DecoLetter.erase u, decoPairU hτ.act hτ.mul pv u)) := by
  cases b
  · simp only [typedDecoPortWord, decoWordAt, Bool.false_eq_true, ↓reduceIte]
    conv_rhs => rw [← mul_inv_cancel_left (wordPerm T.σ (((P.word i).map Prod.fst).map lo)) l]
    rw [← dual_typedDecoWordAt hmate hdual]
    simp only [List.map_reverse, List.map_map, Function.comp_def, DecoLetter.erase_dual]
    have h := map_decoPair_typedDecoWord hτ pv hmate hdual P i
      ((wordPerm T.σ (((P.word i).map Prod.fst).map lo))⁻¹ * l)
    have h' := congrArg (fun w => (w.map fun p => (dualLabelled p.1, p.2)).reverse) h
    simp only [List.map_map, Function.comp_def] at h'
    exact h'
  · simp only [typedDecoPortWord, decoWordAt, ↓reduceIte]
    exact map_decoPair_typedDecoWord hτ pv hmate hdual P i l

/-- **A reference at a typed key reads the word of its port along its running lifts** (Lemmas 14.24 and 14.37): at
a port typed by the product of the lift and the twist of the member, the word of the port read at the
typed datum from the lift under the member is the selected word of the reference to the typed copy of the port at the
lift, with the slot permutation of the member. -/
theorem readWord_memberRef [RT.PrincipalReaders]
    (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (κ : ℕ → H) (st : ℕ × ℕ → H × Fin R₀.letters)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (j : ℕ) (b : Bool) (l : H) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * x.right)) :
    (tdMemberReading T lo tl hreaders (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ) hτ.act hτ.mul
        pv).readWord l x (decoWordAt P j b) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (memberRef T lo P hτ.act hτ.mul j b l x) := by
  set DT := tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ with hDT
  rw [den_memberRef, readWord_tdMemberReading]
  have key : ∀ t ∈ typedDecoPortWord T lo tl P j b l,
      DT.selOf x.left t = DT.selOf (x * decoPair hτ pv P t).left (t.1, (t.2.1, [])) := by
    intro t ht
    have Adec := typesPort_decos hτ st hpos hlo hdual hsd P pv κ hκ j b l x.right h t ht
    have hp : (x.left * (t.2.2.map DT.decoVal).prod) (RT.letterSort (DT.lo t.1)) =
        ((x * decoPair hτ pv P t).left * (([] : List ℕ).map DT.decoVal).prod) (RT.letterSort (DT.lo t.1)) := by
      rw [Pi.mul_apply, Pi.mul_apply, List.map_nil, List.prod_nil, Pi.one_apply, mul_one, SemidirectProduct.mul_left,
        actHom_apply, Pi.mul_apply]
      exact congrArg (x.left (RT.letterSort (DT.lo t.1)) * ·) Adec
    unfold DecoReading.selOf
    dsimp only
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    rw [RecordDatum.readerAct_val, RecordDatum.readerAct_val, hp]
  rw [List.map_congr_left key]
  have hF := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j b l
  have e₁ := congrArg (List.map fun p : (Letter × (ℕ × ℕ)) × (RT.Perms ⋊[actHom hτ.act hτ.mul] H) =>
    DT.selOf (x * p.2).left (p.1.1, (p.1.2, []))) hF
  simp only [List.map_map, Function.comp_def] at e₁
  exact e₁.symm

end Bridge

end SymPlGH.Record.Direct
