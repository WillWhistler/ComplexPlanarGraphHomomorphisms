module

public import SymPlGH.Even.Direct.Elim.ElimTypingClose
public import SymPlGH.Even.Direct.TD.TDOracleMerge

/-!
# The typing of the merged values

Lemmas 13.25 and 14.37 (every key so generated is typed by the propagation rules; the rails put back into the values of
the keys, the rails being summed letters).

A value with members at the lifts is typed at the lifts of its letters whether or not the clause of a reference asks
for a word with letters: a port of empty word is typed at every lift (`typedSelLM_iff_typedSelM`), and the data of
its letters do not depend on the lift of a reference without letters (`selDataLM_eq_selDataM`).

The typing is read off the data of the letters. A datum is typed (`DatumTyped`) when the twist of its value carries the
sort of the start reader of its label to the sort of its typed letter; a port under a member is typed at the lift of
its first letter times the twist of the member exactly when its data are (`typesPort_iff_segData`), so a value is typed
exactly when all its data are (`typedSelM_iff_datumTyped`). Two data reading the same letter are typed together
(`datumTyped_congr`). So a value whose data read those of a typed value off a set of letters, and whose data on that
set are typed, is typed (`typedSelM_of_sameData`); at a set of letters on which the start reader of every label read
there has the sort of the letter at every lift, the data on the set are typed at every value
(`datumTyped_of_letters`). The merged values of a table are typed when the data of every merged value read those of a
typed value off the summed letters (`typedMergedL_of_data`), and so are the merged values of the route
(`routeTypedMerged_of_data`), the compact values being typed when the oracle is (`typedSelM_of_typedRefsL`).

The summed letters need the sorts of the start readers only at the nodes the values read (`RefsIn`): the data on the
set of the values reading nodes of a set are typed when the start readers at the summed letters of those nodes have
their sorts (`datumTyped_of_letters_on`), and so are the merged values (`typedMergedL_of_data_on`,
`routeTypedMerged_of_data_on`). Over a program with nodes appended whose read letters are letters of letter nodes of
the program, the default letter of a read label is read on the program (`labelNodeLetter_append`), so the start
readers at the summed letters of the nodes read have their sorts from the letter nodes of the program alone
(`routeStart_railSorts_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Bridge

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)

omit [Fintype H] in
/-- **The two typings of a value with members at the lifts are one**: a port of empty word is typed at every lift. -/
theorem typedSelLM_iff_typedSelM : ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
    TypedSelLM hτ st pv P (lo := lo) σ ls ↔ TypedSelM hτ pv lo P st σ ls
  | .lit _, _ => Iff.rfl
  | .ref j x b, ls => by
      refine ⟨fun h _ => h, fun h => ?_⟩
      by_cases hne : (decoWordAt P j b).length = 0
      · have hw : P.word j = [] := by
          rw [length_decoWordAt] at hne
          exact List.eq_nil_of_length_eq_zero hne
        exact typesPort_of_word_nil T lo st (fun h => (pv h).right) P hw b _
      · exact h hne
  | .cat x y, ls => and_congr (typedSelLM_iff_typedSelM x ls) (typedSelLM_iff_typedSelM y _)
  | .dupRef _ _ _ _, _ => Iff.rfl

end Bridge

/-! ## The typing read off the data -/

section Datum

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)

/-- **A typed datum** (Lemma 14.37, letter by letter): at a decorated letter at a value, the twist `rt` of the
value carries the sort of the start reader of its label to the sort of its typed letter; an explicit letter always. -/
def DatumTyped {M : Type} (rt : M → H) (st : ℕ × ℕ → H × Fin R₀.letters) (loT : Letter → Fin RT.letters) :
    LetterDatum RT M → Prop
  | .inl d => RT.letterSort (T.lo ((st d.1.2.1).1 * (rt d.2)⁻¹) (st d.1.2.1).2) = RT.letterSort (loT d.1.1)
  | .inr _ => True

end Datum

/-- Every member of the left list of a pointwise relation is related to a member of the right list. -/
theorem exists_mem_of_forall₂ {α β : Type} {Rr : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ Rr l l' → ∀ a ∈ l, ∃ b ∈ l', Rr a b
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hab t, a, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨b, hb, hr⟩ := exists_mem_of_forall₂ t a h
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

section Reads

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **A term reading nodes of a set**: every reference of the term refers to a node of the set. -/
def RefsIn {M : Type} (rd : ℕ → Prop) : DecoSel R₀ M → Prop
  | .lit _ => True
  | .ref j _ _ => rd j
  | .cat x y => RefsIn rd x ∧ RefsIn rd y
  | .dupRef _ _ _ _ => True

end Reads

section Data

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **A port under a member is typed exactly when its data are** Lemma 14.37, at the lift of its first letter
times the twist of the member: the data of the port are its typed letters at the member times their decorations
(`typesPort_letters`, `typesNode_of_letters`). -/
theorem typesPort_iff_segData
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (j : ℕ) (b : Bool) (x : RT.Perms ⋊[actHom hτ.act hτ.mul] H) (l : H) :
    TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * x.right) ↔
      ∀ d ∈ segData hτ pv lo tl P j b x l, DatumTyped T (fun y => y.right) st loT d := by
  have key : ∀ t : DecoLetter, DatumTyped T (fun y => y.right) st loT
        (Sum.inl (t, x * decoPair hτ pv P t) : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) ↔
      RT.letterSort (T.lo ((st t.2.1).1 * (x.right * decoTw H (fun h => (pv h).right) P t)⁻¹) (st t.2.1).2) =
        RT.letterSort (loT t.1) := by
    intro t
    simp only [DatumTyped, SemidirectProduct.mul_right, decoPair_right]
  constructor
  · intro h d hd
    unfold segData at hd
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hd
    exact (key t).mpr (typesPort_letters st _ hsortR hlo hsd P j b l x.right h t ht)
  · intro h
    have hmem : ∀ t ∈ typedDecoPortWord T lo tl P j b l, DatumTyped T (fun y => y.right) st loT
        (Sum.inl (t, x * decoPair hτ pv P t) : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) := by
      intro t ht
      refine h _ ?_
      unfold segData
      exact List.mem_map_of_mem (f := fun t => (Sum.inl (t, x * decoPair hτ pv P t) :
        LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H))) ht
    cases b
    · simp only [TypesPort, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc]
      refine typesNode_of_letters st _ hsortR hlo hsd P j _ x.right fun t ht => ?_
      have hd : DecoLetter.dual t ∈ typedDecoPortWord T lo tl P j false l := by
        simp only [typedDecoPortWord, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_map_of_mem (List.mem_reverse.mpr ht)
      have := (key _).mp (hmem _ hd)
      change RT.letterSort (T.lo ((st t.2.1).1 * (x.right * decoTw H (fun h => (pv h).right) P t)⁻¹) (st t.2.1).2) =
        RT.letterSort (loT (dualLetter t.1)) at this
      rwa [hsd] at this
    · simp only [TypesPort, ↓reduceIte]
      refine typesNode_of_letters st _ hsortR hlo hsd P j l x.right fun t ht => (key t).mp (hmem t ?_)
      simpa only [typedDecoPortWord, ↓reduceIte] using ht

/-- **A value with members at the lifts is typed exactly when its data are** Lemma 14.37. -/
theorem typedSelM_iff_datumTyped
    (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
      RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H),
      TypedSelM hτ pv lo P st σ ls ↔ ∀ d ∈ selDataM hτ pv lo tl P σ ls, DatumTyped T (fun y => y.right) st loT d
  | .lit _, _ => by
      simp only [TypedSelM, selDataM, List.mem_map, true_iff]
      rintro d ⟨e, -, rfl⟩
      trivial
  | .ref j x b, ls => by
      simp only [TypedSelM, selDataM]
      by_cases he : (decoWordAt P j b).length = 0
      · have h₀ : segData hτ pv lo tl P j b x (refLiftL P j b ls) = [] := by
          unfold segData
          rw [List.map_eq_nil_iff]
          exact List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact he)
        rw [h₀]
        simp [he]
      · have hl : refLiftL P j b ls = ls.headD 1 := by
          unfold refLiftL
          exact ite_eq_right he
        rw [hl]
        exact ⟨fun h => (typesPort_iff_segData hτ pv P st hsortR hlo hsd j b x _).mp (h he),
          fun h _ => (typesPort_iff_segData hτ pv P st hsortR hlo hsd j b x _).mpr h⟩
  | .cat x y, ls => by
      simp only [TypedSelM, selDataM, List.mem_append]
      rw [typedSelM_iff_datumTyped hsortR hlo hsd x ls, typedSelM_iff_datumTyped hsortR hlo hsd y]
      constructor
      · rintro ⟨h1, h2⟩ d (hd | hd)
        exacts [h1 d hd, h2 d hd]
      · intro h
        exact ⟨fun d hd => h d (Or.inl hd), fun d hd => h d (Or.inr hd)⟩
  | .dupRef _ _ _ _, _ => by
      simp [TypedSelM, selDataM]

omit [Fintype H] in
/-- **Two data reading the same letter are typed together** (`SameDatum`): two values with one list on the global
slots carry the sort of a start reader to one sort, its slots being moved by the twists of the values. -/
theorem datumTyped_congr (hpos : ∀ a, 0 < R₀.readerCount a) :
    ∀ {d d' : LetterDatum RT (RT.Perms ⋊[actHom hτ.act hτ.mul] H)}, SameDatum hτ (loT := loT) d d' →
      (DatumTyped T (fun y => y.right) st loT d ↔ DatumTyped T (fun y => y.right) st loT d')
  | .inl d, .inl d', h => by
      obtain ⟨hl, hlab, hv⟩ := h
      simp only [DatumTyped]
      rw [← hlab, ← hl]
      have hsort : ∀ (u : RT.Perms ⋊[actHom hτ.act hτ.mul] H)
          (i : Fin (RT.readerCount (T.lo (st d.1.2.1).1 (st d.1.2.1).2))),
          ((listHom hτ.act hτ.mul u)
            ⟨RT.letterSort (T.lo (st d.1.2.1).1 (st d.1.2.1).2), RT.readerSlot _ i⟩).1 =
            RT.letterSort (T.lo ((st d.1.2.1).1 * u.right⁻¹) (st d.1.2.1).2) :=
        fun u i => congrArg Sigma.fst (hτ.letter u.right _ _ i)
      have i : Fin (RT.readerCount (T.lo (st d.1.2.1).1 (st d.1.2.1).2)) := ⟨0, by rw [hreaders]; exact hpos _⟩
      rw [← hsort d.2 i, ← hsort d'.2 i, hv]
  | .inr _, .inr _, _ => Iff.rfl
  | .inl _, .inr _, h => h.elim
  | .inr _, .inl _, h => h.elim

/-- **A value whose data read those of a typed value off a set of letters is typed when its data on the set are**
Lemma 14.37, the two values read over two programs. -/
theorem typedSelM_of_sameData (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (P' : DecoProgram) (σ σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls ls' : List H)
    (h' : TypedSelM hτ pv lo P' st σ' ls')
    (hsame : List.Forall₂ (SameDatum hτ (loT := loT))
      ((selDataM hτ pv lo tl P σ ls).filter fun d => !q (d.letter loT))
      ((selDataM hτ pv lo tl P' σ' ls').filter fun d => !q (d.letter loT)))
    (hq : ∀ d ∈ selDataM hτ pv lo tl P σ ls, q (d.letter loT) = true → DatumTyped T (fun y => y.right) st loT d) :
    TypedSelM hτ pv lo P st σ ls := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have h'' := (typedSelM_iff_datumTyped hτ pv P' st hsortR hlo hsd σ' ls').mp h'
  refine (typedSelM_iff_datumTyped hτ pv P st hsortR hlo hsd σ ls).mpr fun d hd => ?_
  cases hqd : q (d.letter loT) with
  | true => exact hq d hd hqd
  | false =>
      obtain ⟨d', hd', hdd⟩ := exists_mem_of_forall₂ hsame d (List.mem_filter.mpr ⟨hd, by simp [hqd]⟩)
      exact (datumTyped_congr hτ st hpos hdd).mpr (h'' d' (List.mem_filter.mp hd').1)

omit [Fintype H] in
/-- Every letter of a typed decorated word is a letter of the word typed at a lift, with its label and decorations. -/
theorem mem_typedDecoWordAt : ∀ (w : DecoWord) (l : H) (t : DecoLetter), t ∈ typedDecoWordAt T lo tl w l →
    ∃ u ∈ w, ∃ m : H, t = (tl u.1 m, u.2)
  | [], _, _, h => absurd h List.not_mem_nil
  | u :: w, l, t, h => by
      rw [typedDecoWordAt_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨u, List.mem_cons_self, l, rfl⟩
      · obtain ⟨u', hu', m, rfl⟩ := mem_typedDecoWordAt w _ t h
        exact ⟨u', List.mem_cons_of_mem _ hu', m, rfl⟩

/-- **Every letter of a typed decorated port is a letter of the port typed at a lift**, with its label. -/
theorem mem_typedDecoPortWord (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (j : ℕ) (b : Bool) (l : H)
    (t : DecoLetter) (ht : t ∈ typedDecoPortWord T lo tl P j b l) :
    ∃ u ∈ decoWordAt P j b, ∃ m : H, t.1 = tl u.1 m ∧ t.2.1 = u.2.1 := by
  have he := map_erase_typedDecoPortWord hmate hdual P j b l
  have hm : t.erase ∈ (typedDecoWordAt T lo tl (decoWordAt P j b) l).map DecoLetter.erase := by
    rw [← he]
    exact List.mem_map_of_mem ht
  obtain ⟨t', ht', hte⟩ := List.mem_map.mp hm
  obtain ⟨u, hu, m, rfl⟩ := mem_typedDecoWordAt (decoWordAt P j b) l t' ht'
  exact ⟨u, hu, m, (congrArg Prod.fst hte).symm, (congrArg Prod.snd hte).symm⟩

/-- **Data on a set of letters read at labels whose start readers have the sort of the letter at every lift are typed**
(Lemma 14.37, at letters on which the lifts act alike): when, at every letter `u` of a port of a node of a set
`rd` whose typed letter at a lift `m` lies in the set `q`, the start reader of the label of `u` has, at every lift, the
sort of the typed letter, every datum on the set `q` of a value reading nodes of `rd` is typed, whatever its value. -/
theorem datumTyped_of_letters_on (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x)) (q : Fin RT.letters → Bool) (rd : ℕ → Prop)
    (hq : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt P j b, ∀ m : H, q (T.lo m (lo u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (st u.2.1).2) = RT.letterSort (T.lo m (lo u.1))) :
    ∀ (σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls : List H), RefsIn rd σ →
      ∀ d ∈ selDataM hτ pv lo tl P σ ls, q (d.letter loT) = true → DatumTyped T (fun y => y.right) st loT d
  | .lit _, _, _, d, hd, _ => by
      simp only [selDataM, List.mem_map] at hd
      obtain ⟨e, -, rfl⟩ := hd
      trivial
  | .ref j x b, ls, hr, d, hd, hqd => by
      simp only [selDataM, segData, List.mem_map] at hd
      obtain ⟨t, ht, rfl⟩ := hd
      obtain ⟨u, hu, m, h1, h2⟩ := mem_typedDecoPortWord P hmate hdual j b _ t ht
      have hq' : q (T.lo m (lo u.1)) = true := by
        rw [← hlo, ← h1]
        exact hqd
      simp only [DatumTyped]
      rw [h2, h1, hlo]
      exact hq j b hr u hu m hq' _
  | .cat x y, ls, hr, d, hd, hqd => by
      simp only [selDataM, List.mem_append] at hd
      rcases hd with hd | hd
      · exact datumTyped_of_letters_on hmate hdual hlo q rd hq x ls hr.1 d hd hqd
      · exact datumTyped_of_letters_on hmate hdual hlo q rd hq y _ hr.2 d hd hqd
  | .dupRef _ _ _ _, _, _, d, hd, _ => by
      simp [selDataM] at hd

end Data

/-! ## The merged values -/

section Merged

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {loT : Letter → Fin RT.letters} (P : DecoProgram) (st : ℕ × ℕ → H × Fin R₀.letters)

/-- **The merged values of a table are typed at the lifts of their keys** Lemma 14.37: when
the merged values read nodes of a set `rd`, the data of the merged value of every key read those of a typed value off
the summed letters `q`, and the start reader of every label read at a summed letter of a node of `rd` has the sort of
the letter at every lift. -/
theorem typedMergedL_of_data_on (hpos : ∀ a, 0 < R₀.readerCount a)
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (rd : ℕ → Prop)
    (hq : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt P j b, ∀ m : H, q (T.lo m (lo u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (st u.2.1).2) = RT.letterSort (T.lo m (lo u.1)))
    (rail : Letter → Bool) (turns : List (ℕ × DecoSel R₀ ℕ)) (origins : ℕ → List (KeyPiece R₀))
    (lifts : List (List H)) (c : CExpr R₀.signature)
    (hrefs : ∀ off < nWord c, RefsIn rd (mergedOracle P pv rail turns origins off))
    (hdat : ∀ off < nWord c, ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
      TypedSelM hτ pv lo P st σ' ls' ∧ List.Forall₂ (SameDatum hτ (loT := loT))
        ((selDataM hτ pv lo tl P (mergedOracle P pv rail turns origins off) (lifts.getD off [])).filter
          fun d => !q (d.letter loT))
        ((selDataM hτ pv lo tl P σ' ls').filter fun d => !q (d.letter loT))) :
    TypedMergedL hτ pv lo st P rail turns origins lifts c := by
  intro off hoff
  obtain ⟨σ', ls', h', hsame⟩ := hdat off hoff
  exact typedSelM_of_sameData hτ pv P st hpos hlo hsd q P _ σ' _ ls' h' hsame
    (datumTyped_of_letters_on hτ pv P st hmate hdual hlo q rd hq _ _ (hrefs off hoff))

end Merged

/-! ## The merged values of the route -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters}

/-- **The merged values of the route are typed** Lemma 14.37: the merged oracle values at the
lifts of the turn coordinates of their word nodes and the merged input values at the left lifts of their inputs, when
the merged values read nodes of a set `rd`, the data of every merged value read those of a typed value off the summed
letters `q`, and the start reader of every label read at a summed letter of a node of `rd` has, at every lift, the
sort of the letter. -/
theorem routeTypedMerged_of_data_on (hpos : ∀ a, 0 < R₀.readerCount a) (X : CompressedExpansion R₀.signature)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y)) (q : Fin RT.letters → Bool)
    (ws : WordProgram) (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters)
    (S : SharedPositions R₀) (P₀ : DecoProgram) (wp : CExpr R₀.signature → List ℕ) (rail : Letter → Bool)
    (origT origI : ℕ → List (KeyPiece R₀)) (rd : ℕ → Prop)
    (hq : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt (compactProg S P₀) j b, ∀ m : H,
      q (T.lo m (X.letterOf u.1)) = true →
        ∀ v : H, RT.letterSort (T.lo v (routeStart T X ws c mk a₀ u.2.1).2) = RT.letterSort (T.lo m (X.letterOf u.1)))
    (hrefsT : ∀ off < nWord c,
      RefsIn rd (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origT off))
    (hrefsI : ∀ off < nWord c,
      RefsIn rd (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off))
    (hdatT : ∀ off < nWord c, ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
      TypedSelM hτ pv X.letterOf (compactProg S P₀) (routeStart T X ws c mk a₀) σ' ls' ∧
        List.Forall₂ (SameDatum hτ (loT := loT))
          ((selDataM hτ pv X.letterOf tl (compactProg S P₀)
            (mergedOracle (compactProg S P₀) pv rail (compactTurns S P₀.length) origT off)
            ((slotLiftsC T X ws wp (EvenProg.outPC T X ws) 1 c).getD off [])).filter fun d => !q (d.letter loT))
          ((selDataM hτ pv X.letterOf tl (compactProg S P₀) σ' ls').filter fun d => !q (d.letter loT)))
    (hdatI : ∀ off < nWord c, ∃ (σ' : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) (ls' : List H),
      TypedSelM hτ pv X.letterOf (compactProg S P₀) (routeStart T X ws c mk a₀) σ' ls' ∧
        List.Forall₂ (SameDatum hτ (loT := loT))
          ((selDataM hτ pv X.letterOf tl (compactProg S P₀)
            (mergedOracle (compactProg S P₀) pv rail (compactInputs S P₀.length) origI off)
            ((inLiftsC (EvenProg.inPC T X ws) (EvenProg.outPC T X ws) 1 c).getD off [])).filter
              fun d => !q (d.letter loT))
          ((selDataM hτ pv X.letterOf tl (compactProg S P₀) σ' ls').filter fun d => !q (d.letter loT))) :
    RouteTypedMerged T hτ pv X ws c mk a₀ S P₀ wp rail origT origI :=
  ⟨typedMergedL_of_data_on hτ pv _ _ hpos hmate hdual hlo hsd q rd hq rail _ origT _ c hrefsT hdatT,
    typedMergedL_of_data_on hτ pv _ _ hpos hmate hdual hlo hsd q rd hq rail _ origI _ c hrefsI hdatI⟩

end Route

/-! ## The start readers of the labels of the summed letters -/

section LabelLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature)

/-- A letter of a port is the letter of a letter node, read forward or as its dual, with its label. -/
theorem exists_letterNode_of_mem_decoWordAt {P : DecoProgram} {j : ℕ} {b : Bool} {u : DecoLetter}
    (hu : u ∈ decoWordAt P j b) :
    ∃ p, DecoNode.letter p ∈ P ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2 := by
  have hdd : ∀ a : Letter, dualLetter (dualLetter a) = a := fun a => by simp [dualLetter]
  have hw : ∃ t ∈ P.word j, (u.1 = t.1 ∨ u.1 = dualLetter t.1) ∧ u.2.1 = t.2.1 := by
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hu
      obtain ⟨t, ht, rfl⟩ := hu
      exact ⟨t, ht, Or.inr rfl, rfl⟩
    · simp only [decoWordAt, ↓reduceIte] at hu
      exact ⟨u, hu, Or.inl rfl, rfl⟩
  obtain ⟨t, ht, h1, h2⟩ := hw
  obtain ⟨p, hp, hp1, hp2⟩ := exists_letterNode_of_mem_word P j t ht
  refine ⟨p, hp, ?_, h2.trans hp2⟩
  rcases h1 with h1 | h1 <;> rcases hp1 with hp1 | hp1
  · exact Or.inl (h1.trans hp1)
  · exact Or.inr (h1.trans hp1)
  · exact Or.inr (by rw [h1, hp1])
  · exact Or.inl (by rw [h1, hp1, hdd])

/-- **The start readers of the labels of the summed letters read their sorts at every lift** (the hypothesis `hq` of
`routeTypedMerged_of_data`): when a label without a start is read by its default letter at the lift `1`, no start
carries a label read at a summed letter, the letter nodes of one label carry one letter up to the dual, and a summed
letter and its dual have the sort of the letter at all lifts. -/
theorem railStarts_of_labelLetters (st : ℕ × ℕ → H × Fin R₀.letters) (mk : StartMarks) (P : DecoProgram)
    (q : Fin RT.letters → Bool) (hst : ∀ lab, (∀ s ∈ mk.1, s.1 ≠ lab) → st lab = (1, labelDefault X P lab))
    (hα : ∀ s ∈ mk.1, ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, ∀ m : H,
      q (T.lo m (X.letterOf u.1)) = true → s.1 ≠ u.2.1)
    (hLL : ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ P → DecoNode.letter l' ∈ P → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1)
    (hpt : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → ∀ v : H,
      RT.letterSort (T.lo v (X.letterOf x)) = RT.letterSort (T.lo m (X.letterOf x)) ∧
        RT.letterSort (T.lo v (X.letterOf (dualLetter x))) = RT.letterSort (T.lo m (X.letterOf x))) :
    ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, ∀ m : H, q (T.lo m (X.letterOf u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (st u.2.1).2) = RT.letterSort (T.lo m (X.letterOf u.1)) := by
  have hdd : ∀ a : Letter, dualLetter (dualLetter a) = a := fun a => by simp [dualLetter]
  intro j b u hu m hqm v
  rw [hst u.2.1 fun s hs => hα s hs j b u hu m hqm]
  obtain ⟨p, hp, hu1, hlab⟩ := exists_letterNode_of_mem_decoWordAt hu
  obtain ⟨o, ho⟩ := letter_labelNodeLetter_mem hp
  have hn : ((labelNodeLetter P p.2).1, o) = p.1 ∨ ((labelNodeLetter P p.2).1, o) = dualLetter p.1 :=
    hLL p (((labelNodeLetter P p.2).1, o), p.2) hp ho rfl
  have hyo : labelNodeLetter P p.2 = ((labelNodeLetter P p.2).1, o) ∨
      labelNodeLetter P p.2 = dualLetter ((labelNodeLetter P p.2).1, o) := by
    cases o
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy : labelNodeLetter P p.2 = p.1 ∨ labelNodeLetter P p.2 = dualLetter p.1 := by
    rcases hyo with hyo | hyo <;> rcases hn with hn | hn
    · exact Or.inl (hyo.trans hn)
    · exact Or.inr (hyo.trans hn)
    · exact Or.inr (by rw [hyo, hn])
    · exact Or.inl (by rw [hyo, hn, hdd])
  have hyu : labelNodeLetter P p.2 = u.1 ∨ labelNodeLetter P p.2 = dualLetter u.1 := by
    rcases hy with hy | hy <;> rcases hu1 with hu1 | hu1
    · exact Or.inl (by rw [hy, hu1])
    · exact Or.inr (by rw [hy, hu1, hdd])
    · exact Or.inr (by rw [hy, hu1])
    · exact Or.inl (by rw [hy, hu1])
  obtain ⟨hs1, hs2⟩ := hpt m u.1 hqm v
  change RT.letterSort (T.lo v (X.letterOf (labelNodeLetter P u.2.1))) = _
  rw [hlab]
  rcases hyu with hyu | hyu
  · rw [hyu]
    exact hs1
  · rw [hyu]
    exact hs2

end LabelLetters

/-! ## The start readers of the route -/

section RouteStarts

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **A label without a start is read at the route by its default letter at the lift `1`.** -/
theorem routeStart_of_unmarked (c : CExpr R₀.signature) (mk : StartMarks) (a₀ : ℕ × ℕ → Fin R₀.letters)
    {lab : ℕ × ℕ} (h : ∀ s ∈ mk.1, s.1 ≠ lab) : routeStart T X ws c mk a₀ lab = (1, a₀ lab) := by
  have hf : mk.1.find? (fun s => s.1 == lab) = none :=
    List.find?_eq_none.mpr fun s hs => by simpa using h s hs
  unfold routeStart
  rw [hf]

/-- **The start readers of the route at the labels of the summed letters read their sorts at every lift** (the
hypothesis `hq` of `routeTypedMerged_of_data`, at the default letters of the labels `labelDefault`): when no start
carries such a label, the letter nodes of one label carry one letter up to the dual, and a summed letter and its
dual have the sort of the letter at all lifts. -/
theorem routeStart_railSorts (c : CExpr R₀.signature) (mk : StartMarks) (P : DecoProgram) (q : Fin RT.letters → Bool)
    (hα : ∀ s ∈ mk.1, ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, ∀ m : H,
      q (T.lo m (X.letterOf u.1)) = true → s.1 ≠ u.2.1)
    (hLL : ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ P → DecoNode.letter l' ∈ P → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1)
    (hpt : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → ∀ v : H,
      RT.letterSort (T.lo v (X.letterOf x)) = RT.letterSort (T.lo m (X.letterOf x)) ∧
        RT.letterSort (T.lo v (X.letterOf (dualLetter x))) = RT.letterSort (T.lo m (X.letterOf x))) :
    ∀ (j : ℕ) (b : Bool), ∀ u ∈ decoWordAt P j b, ∀ m : H, q (T.lo m (X.letterOf u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (routeStart T X ws c mk (labelDefault X P) u.2.1).2) =
        RT.letterSort (T.lo m (X.letterOf u.1)) :=
  railStarts_of_labelLetters T X (routeStart T X ws c mk (labelDefault X P)) mk P q
    (fun _ h => routeStart_of_unmarked T X ws c mk _ h) hα hLL hpt

omit [Group H] in
/-- **The letter of a label carried by a letter node of a program is the letter of the label on the program with nodes
appended.** -/
theorem labelNodeLetter_append {P₀ E : DecoProgram} {p : Letter × (ℕ × ℕ)} (hp : DecoNode.letter p ∈ P₀) :
    labelNodeLetter (P₀ ++ E) p.2 = labelNodeLetter P₀ p.2 := by
  have hsome : (P₀.findSome? (nodeLetterAt p.2)).isSome = true :=
    List.findSome?_isSome_iff.mpr ⟨_, hp, by simp [nodeLetterAt]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
  unfold labelNodeLetter
  rw [List.findSome?_append, hx]
  rfl

/-- **The start readers of the route at the labels of the summed letters of the nodes read read their sorts at every
lift** (the hypothesis `hq` of `routeTypedMerged_of_data_on`, at the default letters of the labels `labelDefault`, over
a program with nodes appended): when every letter of a node read is the letter of a letter node of the program up to
the dual, with its label, no start carries the label of a rail letter node of the program, the letter nodes of one
label of the program carry one letter up to the dual, and a summed letter and its dual have the sort of the letter at
all lifts. -/
theorem routeStart_railSorts_reads (c : CExpr R₀.signature) (mk : StartMarks) (P₀ E : DecoProgram)
    (q : Fin RT.letters → Bool) (rail : Letter → Bool) (rd : ℕ → Prop)
    (hread : ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt (P₀ ++ E) j b,
      ∃ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ ∧ (u.1 = p.1 ∨ u.1 = dualLetter p.1) ∧ u.2.1 = p.2)
    (hαN : ∀ s ∈ mk.1, ∀ p : Letter × (ℕ × ℕ), DecoNode.letter p ∈ P₀ → rail p.1 = true → s.1 ≠ p.2)
    (hrd : ∀ x, rail (dualLetter x) = rail x)
    (hqr : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → rail x = true)
    (hLL : ∀ l l' : Letter × (ℕ × ℕ), DecoNode.letter l ∈ P₀ → DecoNode.letter l' ∈ P₀ → l.2 = l'.2 →
      l'.1 = l.1 ∨ l'.1 = dualLetter l.1)
    (hpt : ∀ (m : H) (x : Letter), q (T.lo m (X.letterOf x)) = true → ∀ v : H,
      RT.letterSort (T.lo v (X.letterOf x)) = RT.letterSort (T.lo m (X.letterOf x)) ∧
        RT.letterSort (T.lo v (X.letterOf (dualLetter x))) = RT.letterSort (T.lo m (X.letterOf x))) :
    ∀ (j : ℕ) (b : Bool), rd j → ∀ u ∈ decoWordAt (P₀ ++ E) j b, ∀ m : H, q (T.lo m (X.letterOf u.1)) = true →
      ∀ v : H, RT.letterSort (T.lo v (routeStart T X ws c mk (labelDefault X (P₀ ++ E)) u.2.1).2) =
        RT.letterSort (T.lo m (X.letterOf u.1)) := by
  have hdd : ∀ a : Letter, dualLetter (dualLetter a) = a := fun a => by simp [dualLetter]
  intro j b hj u hu m hqm v
  obtain ⟨p, hp, hu1, hlab⟩ := hread j b hj u hu
  have hrail : rail p.1 = true := by
    have h := hqr m u.1 hqm
    rcases hu1 with hu1 | hu1
    · rwa [hu1] at h
    · rwa [hu1, hrd] at h
  rw [routeStart_of_unmarked T X ws c mk _ (fun s hs => by rw [hlab]; exact hαN s hs p hp hrail)]
  change RT.letterSort (T.lo v (X.letterOf (labelNodeLetter (P₀ ++ E) u.2.1))) = _
  rw [hlab, labelNodeLetter_append hp]
  obtain ⟨o, ho⟩ := letter_labelNodeLetter_mem hp
  have hn : ((labelNodeLetter P₀ p.2).1, o) = p.1 ∨ ((labelNodeLetter P₀ p.2).1, o) = dualLetter p.1 :=
    hLL p (((labelNodeLetter P₀ p.2).1, o), p.2) hp ho rfl
  have hyo : labelNodeLetter P₀ p.2 = ((labelNodeLetter P₀ p.2).1, o) ∨
      labelNodeLetter P₀ p.2 = dualLetter ((labelNodeLetter P₀ p.2).1, o) := by
    cases o
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hy : labelNodeLetter P₀ p.2 = p.1 ∨ labelNodeLetter P₀ p.2 = dualLetter p.1 := by
    rcases hyo with hyo | hyo <;> rcases hn with hn | hn
    · exact Or.inl (hyo.trans hn)
    · exact Or.inr (hyo.trans hn)
    · exact Or.inr (by rw [hyo, hn])
    · exact Or.inl (by rw [hyo, hn, hdd])
  have hyu : labelNodeLetter P₀ p.2 = u.1 ∨ labelNodeLetter P₀ p.2 = dualLetter u.1 := by
    rcases hy with hy | hy <;> rcases hu1 with hu1 | hu1
    · exact Or.inl (by rw [hy, hu1])
    · exact Or.inr (by rw [hy, hu1, hdd])
    · exact Or.inr (by rw [hy, hu1])
    · exact Or.inl (by rw [hy, hu1])
  obtain ⟨hs1, hs2⟩ := hpt m u.1 hqm v
  rcases hyu with hyu | hyu
  · rw [hyu]
    exact hs1
  · rw [hyu]
    exact hs2

end RouteStarts

end SymPlGH.Record.Direct
