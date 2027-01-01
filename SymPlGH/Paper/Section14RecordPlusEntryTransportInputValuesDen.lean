module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesFlow

/-!
# The input word of a reference read from two decorated programs (Section 14.10; proof of Lemma 14.23)

A reference read from a lift at the typed datum, untyped, depends only on the letters and the labels of the word of its
node and on the values of its member times the decorations of every letter (`selOf_typesPort`). So two references, to
nodes of two decorated programs whose words have the same letters and labels and whose letters carry the same values,
read from one lift, have the same untyped selected word, and the port of the second is typed as soon as the port of
the first is (`untypeSel_den_ref_eq`). This carries the input word of a transport of `D⁺` to the evaluation expression,
whose input reference reads the same word with the same values.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} [RT.PrincipalReaders] {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (st : ℕ × ℕ → H × Fin R₀.letters) (D₀ : DecoReading R₀) (un : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (un a) = RT.readerCount a) (hun : ∀ x, RT.readerCount x = R₀.readerCount (un x))

/-- **The typed letters of a reference read from a lift**: the selected word is the typed decorated word of its port
read under the member, and the `k`-th typed letter is the letter `k` of the word typed at its running lift, with its
label, carrying the values of its decorations. -/
theorem den_ref_facts (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H) (j m : ℕ) (l : H) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (.ref j (pv m).left true) l) =
      (typedDecoPortWord T lo tl P j true l).map
        ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left) ∧
    (typedDecoPortWord T lo tl P j true l).length = (P.word j).length ∧
    ∀ k (hk : k < (P.word j).length),
      DecoLetter.erase ((typedDecoPortWord T lo tl P j true l)[k]'(by
          rw [length_typedDecoPortWord_eq]; exact hk)) =
        (tl (P.word j)[k].1 (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map lo) * l), (P.word j)[k].2.1) ∧
      decoPair hτ pv P ((typedDecoPortWord T lo tl P j true l)[k]'(by
          rw [length_typedDecoPortWord_eq]; exact hk)) = decoPairU hτ.act hτ.mul pv (P.word j)[k] := by
  have hdw : decoWordAt P j true = P.word j := rfl
  set W := typedDecoPortWord T lo tl P j true l with hW
  have hWl : W.length = (P.word j).length := by rw [hW, length_typedDecoPortWord_eq, hdw]
  refine ⟨?_, hWl, fun k hk => ?_⟩
  · by_cases h0 : (decoWordAt P j true).length = 0
    · have h1 : typedDecoPortWord T lo tl P j true (refLiftZ P j true l) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact h0)
      have h2 : W = [] := List.eq_nil_of_length_eq_zero (by rw [hW, length_typedDecoPortWord_eq]; exact h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, h1, show typedDecoPortWord T lo tl P j true l = [] from h2]
    · have hr : refLiftZ P j true l = l := by unfold refLiftZ; exact ite_eq_right_iff.mpr (fun h => absurd h h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, hr]
  · have hmap := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j true l
    rw [← hW, hdw] at hmap
    set U := typedDecoWordAt T lo tl (P.word j) l with hU
    have hUl : U.length = (P.word j).length := length_typedDecoWordAt _ _ _ _ _
    have h1 := congrArg (fun w => w[k]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < W.length by omega),
      List.getElem?_eq_getElem (show k < U.length by omega), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h1
    have hUk : U[k]'(by omega) = (tl (P.word j)[k].1
        (wordPerm T.σ ((((P.word j).take k).map Prod.fst).map lo) * l), (P.word j)[k].2) :=
      CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) (P.word j) l k hk
    rw [hUk] at h1
    exact ⟨h1.1, h1.2⟩

/-- **Two references reading the same letters with the same values and starts have the same untyped selected word**,
and the port of the second is typed when the port of the first is (Section 14.10): at nodes `j`,
`j'` of two decorated programs whose words have the same letters, whose labels have the same start readers (`st`,
`st'`) and the same starts (`D₀`, `D₀'`), and whose letters carry the same products of the member and the decorations,
read from one lift. -/
theorem untypeSel_den_ref_eq (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin R₀.letters) (D₀' : DecoReading R₀)
    (P P' : DecoProgram) (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) P i v → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) P' i v →
      TypesNode T lo st' (fun h => (pv' h).right) P' i (κ' i))
    (j j' m m' : ℕ) (l : H)
    (hw : (P'.word j').map Prod.fst = (P.word j).map Prod.fst)
    (hlab : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      st' (P'.word j')[k].2.1 = st (P.word j)[k].2.1 ∧
        ∀ a, (D₀'.start (P'.word j')[k].2.1 a).val = (D₀.start (P.word j)[k].2.1 a).val)
    (hv : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      pv' m' * decoPairU hτ.act hτ.mul pv' (P'.word j')[k] = pv m * decoPairU hτ.act hτ.mul pv (P.word j)[k])
    (hty : TypesPort T lo st (fun h => (pv h).right) P (j, true) (l * (pv m).right)) :
    TypesPort T lo st' (fun h => (pv' h).right) P' (j', true) (l * (pv' m').right) ∧
    untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ')
        (typedSelZ T lo hreaders P' (.ref j' (pv' m').left true) l)) =
      untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (.ref j (pv m).left true) l)) := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have hlen : (P'.word j').length = (P.word j).length := by
    have := congrArg List.length hw; simpa using this
  have hwk : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      (P'.word j')[k].1 = (P.word j)[k].1 := by
    intro k hk hk'
    have := congrArg (fun w => w[k]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
      Option.some.injEq] at this
    exact this
  have hpre : ∀ k, (((P'.word j').take k).map Prod.fst) = (((P.word j).take k).map Prod.fst) := by
    intro k
    rw [List.map_take, List.map_take, hw]
  have hright : ∀ k (hk : k < (P.word j).length) (hk' : k < (P'.word j').length),
      (pv' m').right * (((P'.word j')[k].2.2).map fun h => (pv' h).right).prod =
        (pv m).right * (((P.word j)[k].2.2).map fun h => (pv h).right).prod := by
    intro k hk hk'
    have e := congrArg SemidirectProduct.right (hv k hk hk')
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right] at e
    unfold decoPairU at e
    rw [decoPairU_right hτ pv', decoPairU_right hτ pv] at e
    exact e
  have hty' : TypesPort T lo st' (fun h => (pv' h).right) P' (j', true) (l * (pv' m').right) := by
    rw [CutGraph.typesPort_iff_typedLetters st' _ hsortR hlo hdual hsd hmate P' j' true _ _]
    rw [CutGraph.typesPort_iff_typedLetters st _ hsortR hlo hdual hsd hmate P j true _ _] at hty
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hdw : decoWordAt P' j' true = P'.word j' := rfl
    have hk' : k < (P'.word j').length := by rw [length_typedDecoWordAt, hdw] at hk; exact hk
    have hkP : k < (P.word j).length := by omega
    have hu0 := hty _ (List.getElem_mem (l := typedDecoWordAt T lo tl (decoWordAt P j true) l)
      (by rw [length_typedDecoWordAt]; exact hkP))
    simp only [show decoWordAt P j true = P.word j from rfl, show decoWordAt P' j' true = P'.word j' from rfl]
      at hu0 ⊢
    rw [CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) _ _ k hk']
    rw [CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) _ _ k hkP] at hu0
    have h1 := hwk k hkP hk'
    have h2 := (hlab k hkP hk').1
    show RT.letterSort (T.lo ((st' (P'.word j')[k].2.1).1 * ((pv' m').right *
        (((P'.word j')[k].2.2).map fun h => (pv' h).right).prod)⁻¹) (st' (P'.word j')[k].2.1).2) =
      RT.letterSort (loT (tl (P'.word j')[k].1 (wordPerm T.σ ((((P'.word j').take k).map Prod.fst).map lo) * l)))
    rw [hright k hkP hk', h1, h2, hpre k]
    exact hu0
  refine ⟨hty', ?_⟩
  obtain ⟨hd, hWl, hWk⟩ := den_ref_facts hτ lo tl loT D₀ un hcount hmate hdual P pv κ j m l
  obtain ⟨hd', hWl', hWk'⟩ := den_ref_facts hτ lo tl loT D₀' un hcount hmate hdual P' pv' κ' j' m' l
  -- the selected letter of a typed letter, untyped
  have key : ∀ (t t' : DecoLetter), t ∈ typedDecoPortWord T lo tl P j true l →
      t' ∈ typedDecoPortWord T lo tl P' j' true l → t'.1 = t.1 → st' t'.2.1 = st t.2.1 →
      (∀ a, (D₀'.start t'.2.1 a).val = (D₀.start t.2.1 a).val) →
      pv' m' * decoPair hτ pv' P' t' = pv m * decoPair hτ pv P t →
      (⟨un ((tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ').selOf (pv' m').left t').1,
          finCongr (hun _) ((tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ').selOf (pv' m').left t').2⟩ :
          Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) =
        ⟨un ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).1,
          finCongr (hun _) ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).2⟩ := by
    intro t t' ht ht' h1 hst hD hV
    obtain ⟨is, his, hslot⟩ := selOf_typesPort hτ st hpos hlo hdual hsd D₀ un hcount P pv κ hκ j true l m hty t ht
    obtain ⟨is', his', hslot'⟩ := selOf_typesPort hτ st' hpos hlo hdual hsd D₀' un hcount P' pv' κ' hκ' j' true l m'
      hty' t' ht'
    obtain ⟨x', lab', dec'⟩ := t'
    obtain ⟨x, lab, dec⟩ := t
    simp only at h1 hst hD hslot hslot' his his'
    subst h1
    rw [hV] at hslot'
    have his_eq : is'.val = is.val := by rw [his, his', hD]
    have hsig : (⟨RT.letterSort (T.lo (st' lab').1 (st' lab').2), is'⟩ : Σ s, Fin (RT.slots s)) =
        ⟨RT.letterSort (T.lo (st lab).1 (st lab).2), is⟩ :=
      sigma_slot_ext (by rw [hst]) his_eq
    have hall := hslot'.trans ((congrArg _ hsig).trans hslot.symm)
    have hval := congrArg (fun p : Σ s, Fin (RT.slots s) => (p.2 : ℕ)) hall
    have r1 := RecordDatum.readerSlot_val (R := RT) (loT x')
      ((tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ').selOf (pv' m').left (x', lab', dec')).2
    have r2 := RecordDatum.readerSlot_val (R := RT) (loT x')
      ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left (x', lab, dec)).2
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    simp only [finCongr_apply, Fin.val_cast]
    exact r1.symm.trans (hval.trans r2)
  rw [hd, hd']
  unfold untypeSel
  rw [List.map_map, List.map_map]
  apply List.ext_getElem (by simp [hWl, hWl', hlen])
  intro k h₁ h₂
  have hk : k < (P.word j).length := by simpa [hWl] using h₂
  have hk' : k < (P'.word j').length := by simpa [hWl'] using h₁
  rw [List.getElem_map, List.getElem_map]
  obtain ⟨hE, hD⟩ := hWk k hk
  obtain ⟨hE', hD'⟩ := hWk' k hk'
  have h1 := hwk k hk hk'
  obtain ⟨hst, hstart⟩ := hlab k hk hk'
  have e2 : ((typedDecoPortWord T lo tl P j true l)[k]'(by rw [hWl]; exact hk)).2.1 = (P.word j)[k].2.1 := by
    have a := congrArg Prod.snd hE; simpa [DecoLetter.erase] using a
  have e2' : ((typedDecoPortWord T lo tl P' j' true l)[k]'(by rw [hWl']; exact hk')).2.1 = (P'.word j')[k].2.1 := by
    have a := congrArg Prod.snd hE'; simpa [DecoLetter.erase] using a
  refine key _ _ (List.getElem_mem _) (List.getElem_mem _) ?_ ?_ ?_ ?_
  · have a := congrArg Prod.fst hE; have b := congrArg Prod.fst hE'
    simp only [DecoLetter.erase] at a b
    rw [a, b, h1, hpre k]
  · rw [e2, e2', hst]
  · intro a; rw [e2, e2']; exact hstart a
  · rw [hD, hD', hv k hk hk']

end SymPlGH.Paper.Section14Record
