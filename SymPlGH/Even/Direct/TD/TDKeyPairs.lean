module

public import SymPlGH.Evaluation.Odd.Record.ReaderPrincipal
public import SymPlGH.Even.Direct.TD.TDKappa
public import SymPlGH.Evaluation.Odd.Record.StoredListPairs

/-!
# The keys of the typed reading as pairs of the semidirect product

Lemmas 14.34 and 14.37 (the position of a letter is the slot image of its start
variable under the product of the decorations on its path, and a decoration node maps the accumulated member
`a` of `G`
to `a h(z)`) and Lemma 14.36 (at a decoration by a group word `h` the table of the child is read at the
relabelling `k l`), read in the labelled frame of Lemmas 14.34 and 14.37 (the list `α_g A_t` of the pair
`(g, t)`; a key is kept only when its sort action sends the start sorts, after the stored decorations,
to the prescribed global reader sorts).

A key of the typed reading is a reference to the typed copy of a port at a lift `l` together with a pair `x` of the
semidirect product of the slot permutations by the lifts, its member the left part of `x`; it is typed when `l` times
the twist of `x` types the port. At a typed key every letter of the port reads, as a global slot, the image of the
global slot of the start of its label under the list of `x` times the decorations of the letter
(`selOf_typesPort_pair`, the form of `selOf_typesPort` at any pair). Below a decoration the typed reading composes the
member with the value of the decoration read at the twist of the copy, `l⁻¹ κ_i`; on a typed key this agrees with the
value read at the twist of the key at the sorts of the letters below (`typedDecoVal_agree`), so the child of a key at a
decoration is read as the key times the value of the decoration (`den_typedDeco_child`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Pairs

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A letter of a typed key reads the list of the pair of the key and its decorations**
(Lemmas 14.34 and 14.37): at a reference to a port typed by the product of its lift and the twist of
a pair `x`, read with the
member the left part of `x`, the selected letter of the typed reading, as a global slot, is the image of the global
slot of the start of its label, at the sort of its start reader, under the list of `x` times the decorations of the
letter. -/
theorem selOf_typesPort_pair [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l
    (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (j : ℕ) (b : Bool) (l : H) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (h : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * x.right)) :
    ∀ t ∈ typedDecoPortWord T lo tl P j b l,
      ∃ is : Fin (RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2))),
        is.val = (D₀.start t.2.1 (untyped (loT t.1))).val ∧
        (⟨RT.letterSort ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf x.left t).1,
            RT.readerSlot ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf x.left t).1
              ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).selOf x.left t).2⟩ :
          Σ s, Fin (RT.slots s)) =
          listHom hτ.act hτ.mul (x * decoPair hτ pv P t)
            ⟨RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2), is⟩ := by
  intro t ht
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have B := typesPort_letters st (fun h => (pv h).right) hsortR hlo hsd P j b l x.right h t ht
  have Adec := typesPort_decos hτ st hpos hlo hdual hsd P pv κ hκ j b l x.right h t ht
  have hslots : RT.readerCount (loT t.1) =
      RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) := by
    rw [RT.readerCount_eq_slots, ← B, ← RT.readerCount_eq_slots, ← RT.readerCount_eq_slots]
    exact (hreaders _ _).trans (hreaders _ _).symm
  have hlt : (D₀.start t.2.1 (untyped (loT t.1))).val < RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)) :=
    lt_of_lt_of_eq (D₀.start t.2.1 (untyped (loT t.1))).isLt ((hcount _).trans hslots)
  have hlt₀ : (D₀.start t.2.1 (untyped (loT t.1))).val < RT.readerCount (T.lo (st t.2.1).1 (st t.2.1).2) := by
    rw [RT.readerCount_eq_slots]
    exact hlt
  have hrs : (⟨_, hlt⟩ : Fin (RT.slots (RT.letterSort (T.lo (st t.2.1).1 (st t.2.1).2)))) =
      RT.readerSlot (T.lo (st t.2.1).1 (st t.2.1).2) ⟨_, hlt₀⟩ :=
    Fin.ext (RT.readerSlot_val (T.lo (st t.2.1).1 (st t.2.1).2) ⟨_, hlt₀⟩).symm
  refine ⟨⟨_, hlt⟩, rfl, ?_⟩
  rw [listHom_apply, Equiv.Perm.mul_apply, SemidirectProduct.mul_right, decoPair_right, hrs,
    hτ.letter _ (st t.2.1).1 (st t.2.1).2]
  refine sigma_slot_ext B.symm ?_
  have hact : ∀ (g : RT.Perms) (a : Fin RT.letters) (i : Fin (RT.readerCount a)),
      (RT.readerAct g a i : ℕ) = (g (RT.letterSort a) (RT.readerSlot a i) : ℕ) := fun g a i => by
    rw [← RT.readerSlot_act, RT.readerSlot_val]
  rw [RT.readerSlot_val]
  unfold DecoReading.selOf
  dsimp only
  rw [hact, val_perm_congr _ B _ (RT.readerSlot (loT t.1)
    ((tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).start t.2.1 (loT t.1)))
    (by simp [tdReading])]
  rw [SemidirectProduct.mul_left, actHom_apply]
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply]
  rw [← Adec]
  rfl

/-- **Below a decoration of a typed key the typed reading reads the value of the decoration at the twist of the key**
(Lemma 14.37), at the sort of every letter below: the copy of the decoration node at the lift `l`
reads the value at the twist `l⁻¹ κ_i`, and two twists typing the node read it alike at the sorts of its letters. -/
theorem typedDecoVal_agree [RT.PrincipalReaders] (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (P : DecoProgram)
    (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (l T₀ : H)
    (hT : TypesNode T lo st (fun h => (pv h).right) P i (l * T₀)) :
    ∀ t ∈ typedDecoWord T lo tl P j l,
      typedDecoVal (fun h => (pv h).left) P act κ (typedAddr i l) (RT.letterSort (loT t.1)) =
        act T₀ (pv h).left (RT.letterSort (loT t.1)) := by
  intro t ht
  have hT' : TypesNode T lo st (fun h => (pv h).right) P j (l * T₀ * (pv h).right) := by
    rw [TypesNode, hn] at hT
    simpa only [hj, ↓reduceDIte] using hT
  have hmem : DecoLetter.decorate (typedAddr i l) t ∈ typedDecoWord T lo tl P i l := by
    rw [typedDecoWord, hn]
    simp only [hj, ↓reduceDIte]
    exact List.mem_map_of_mem ht
  have A1 := typesNode_decos hτ st hpos hlo hdual hsd P pv κ hκ i l T₀ hT _ hmem
  have A2 := typesNode_decos hτ st hpos hlo hdual hsd P pv κ hκ j l (T₀ * (pv h).right) (by rwa [← mul_assoc]) t ht
  change ((typedDecoVal (fun h => (pv h).left) P act κ (typedAddr i l)) *
      (t.2.2.map (typedDecoVal (fun h => (pv h).left) P act κ)).prod) (RT.letterSort (loT t.1)) =
    act T₀ (decoPair hτ pv P (DecoLetter.decorate (typedAddr i l) t)).left (RT.letterSort (loT t.1)) at A1
  rw [decoPair_decorate hτ pv hn l t, SemidirectProduct.mul_left, actHom_apply, act_mul_of hτ.act,
    act_act_of hτ.act hτ.mul, Pi.mul_apply, Pi.mul_apply, ← A2] at A1
  exact mul_right_cancel A1

/-- **The child of a typed key at a decoration is read as the key times the value of the decoration** (Lemma 14.36: at
a decoration by a group word `h` the table of the child is read at the relabelling `k l`, and each value fibre
is intersected with the child table at the composed key): on a key typed by the product of the lift and
the twist of the pair `x`, the reference to the child read with the member of the key composed with the decoration of
the typed reading reads the same selected word as the reference to the child read with the left part of `x` times the
value of the decoration. -/
theorem den_typedDeco_child [RT.PrincipalReaders]
    (hpos : ∀ a, 0 < readers a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (D₀ : DecoReading R₀)
    (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H)
    (hκ : ∀ i u, TypesNode T lo st (fun h => (pv h).right) P i u → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    {i h j : ℕ} (hn : P.node i = .deco h j) (hj : j < i) (l : H) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
    (hT : TypesNode T lo st (fun h => (pv h).right) P i (l * x.right)) (b : Bool) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (.ref (typedAddr j l) (x.left * (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).decoVal
          (typedAddr i l)) b) =
      DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ)
        (.ref (typedAddr j l) (x * pv h).left b) := by
  have hagree := typedDecoVal_agree hτ st hpos hlo hdual hsd P pv κ hκ hn hj l x.right hT
  have hsort : ∀ t ∈ typedDecoWord T lo tl P j l,
      (x.left * (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).decoVal (typedAddr i l))
          (RT.letterSort (loT t.1)) = (x * pv h).left (RT.letterSort (loT t.1)) := by
    intro t ht
    rw [SemidirectProduct.mul_left, actHom_apply, Pi.mul_apply, Pi.mul_apply]
    congr 1
    exact hagree t ht
  refine den_ref_congr _ _ fun t ht => ?_
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, word_typedDecoProgram, List.mem_map,
      List.mem_reverse] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    change (x.left * (tdReading D₀ loT untyped hcount (fun h => (pv h).left) P act κ).decoVal (typedAddr i l))
        (RT.letterSort (loT (dualLetter t'.1))) = (x * pv h).left (RT.letterSort (loT (dualLetter t'.1)))
    rw [hsd]
    exact hsort t' ht'
  · simp only [decoWordAt, ↓reduceIte, word_typedDecoProgram] at ht
    exact hsort t ht

end Pairs

end SymPlGH.Record.Direct
