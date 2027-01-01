module

public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputValuesDen

/-!
# The selected word of a reference in either orientation, read from two decorated programs (Section 14.10; proof of
Lemma 14.23)

A reference read from a lift at the typed datum, in either orientation of its port, untyped, depends only on the
letters and the labels of the word of its port and on the values of its member times the decorations of every letter
(`untypeSel_den_ref_eq_at`): the orientation `b` of the port read forwards or as its genuine dual.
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
theorem den_ref_facts_at (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (P : DecoProgram) (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ : ℕ → H) (j m : ℕ) (b : Bool) (l : H) :
    DecoSel.den (typedDecoProgram T lo tl P) (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (.ref j (pv m).left b) l) =
      (typedDecoPortWord T lo tl P j b l).map
        ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left) ∧
    (typedDecoPortWord T lo tl P j b l).length = (decoWordAt P j b).length ∧
    ∀ k (hk : k < (decoWordAt P j b).length),
      DecoLetter.erase ((typedDecoPortWord T lo tl P j b l)[k]'(by
          rw [length_typedDecoPortWord_eq]; exact hk)) =
        (tl (decoWordAt P j b)[k].1 (wordPerm T.σ ((((decoWordAt P j b).take k).map Prod.fst).map lo) * l), (decoWordAt P j b)[k].2.1) ∧
      decoPair hτ pv P ((typedDecoPortWord T lo tl P j b l)[k]'(by
          rw [length_typedDecoPortWord_eq]; exact hk)) = decoPairU hτ.act hτ.mul pv (decoWordAt P j b)[k] := by
  set W := typedDecoPortWord T lo tl P j b l with hW
  have hWl : W.length = (decoWordAt P j b).length := by rw [hW, length_typedDecoPortWord_eq]
  refine ⟨?_, hWl, fun k hk => ?_⟩
  · by_cases h0 : (decoWordAt P j b).length = 0
    · have h1 : typedDecoPortWord T lo tl P j b (refLiftZ P j b l) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_typedDecoPortWord_eq]; exact h0)
      have h2 : W = [] := List.eq_nil_of_length_eq_zero (by rw [hW, length_typedDecoPortWord_eq]; exact h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, h1, show typedDecoPortWord T lo tl P j b l = [] from h2]
    · have hr : refLiftZ P j b l = l := by unfold refLiftZ; exact ite_eq_right_iff.mpr (fun h => absurd h h0)
      show (decoWordAt _ _ _).map _ = _
      rw [decoWordAt_typedDecoProgram, hr]
  · have hmap := map_decoPair_typedDecoPortWord hτ pv hmate hdual P j b l
    rw [← hW] at hmap
    set U := typedDecoWordAt T lo tl (decoWordAt P j b) l with hU
    have hUl : U.length = (decoWordAt P j b).length := length_typedDecoWordAt _ _ _ _ _
    have h1 := congrArg (fun w => w[k]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show k < W.length by omega),
      List.getElem?_eq_getElem (show k < U.length by omega), Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h1
    have hUk : U[k]'(by omega) = (tl (decoWordAt P j b)[k].1
        (wordPerm T.σ ((((decoWordAt P j b).take k).map Prod.fst).map lo) * l), (decoWordAt P j b)[k].2) :=
      CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) (decoWordAt P j b) l k hk
    rw [hUk] at h1
    exact ⟨h1.1, h1.2⟩

/-- **Two references reading the same letters with the same values and starts have the same untyped selected word**,
and the port of the second is typed when the port of the first is (Section 14.10): at nodes `j`,
`j'` of two decorated programs whose words have the same letters, whose labels have the same start readers (`st`,
`st'`) and the same starts (`D₀`, `D₀'`), and whose letters carry the same products of the member and the decorations,
read from one lift. -/
theorem untypeSel_den_ref_eq_at (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin R₀.letters) (D₀' : DecoReading R₀)
    (P P' : DecoProgram) (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) P i v → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) P' i v →
      TypesNode T lo st' (fun h => (pv' h).right) P' i (κ' i))
    (j j' m m' : ℕ) (b : Bool) (l : H)
    (hw : (decoWordAt P' j' b).map Prod.fst = (decoWordAt P j b).map Prod.fst)
    (hlab : ∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
      st' (decoWordAt P' j' b)[k].2.1 = st (decoWordAt P j b)[k].2.1 ∧
        ∀ a, (D₀'.start (decoWordAt P' j' b)[k].2.1 a).val = (D₀.start (decoWordAt P j b)[k].2.1 a).val)
    (hv : ∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
      pv' m' * decoPairU hτ.act hτ.mul pv' (decoWordAt P' j' b)[k] = pv m * decoPairU hτ.act hτ.mul pv (decoWordAt P j b)[k])
    (hty : TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * (pv m).right)) :
    TypesPort T lo st' (fun h => (pv' h).right) P' (j', b) (l * (pv' m').right) ∧
    untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P')
        (tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ')
        (typedSelZ T lo hreaders P' (.ref j' (pv' m').left b) l)) =
      untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
        (typedSelZ T lo hreaders P (.ref j (pv m).left b) l)) := by
  have hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H),
      RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
        RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b) :=
    fun _ _ _ _ v h => letterSort_mul_right_congr hτ hpos v h
  have hlen : (decoWordAt P' j' b).length = (decoWordAt P j b).length := by
    have := congrArg List.length hw; simpa using this
  have hwk : ∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
      (decoWordAt P' j' b)[k].1 = (decoWordAt P j b)[k].1 := by
    intro k hk hk'
    have := congrArg (fun w => w[k]?) hw
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
      Option.some.injEq] at this
    exact this
  have hpre : ∀ k, (((decoWordAt P' j' b).take k).map Prod.fst) = (((decoWordAt P j b).take k).map Prod.fst) := by
    intro k
    rw [List.map_take, List.map_take, hw]
  have hright : ∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
      (pv' m').right * (((decoWordAt P' j' b)[k].2.2).map fun h => (pv' h).right).prod =
        (pv m).right * (((decoWordAt P j b)[k].2.2).map fun h => (pv h).right).prod := by
    intro k hk hk'
    have e := congrArg SemidirectProduct.right (hv k hk hk')
    rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right] at e
    unfold decoPairU at e
    rw [decoPairU_right hτ pv', decoPairU_right hτ pv] at e
    exact e
  have hty' : TypesPort T lo st' (fun h => (pv' h).right) P' (j', b) (l * (pv' m').right) := by
    rw [CutGraph.typesPort_iff_typedLetters st' _ hsortR hlo hdual hsd hmate P' j' b _ _]
    rw [CutGraph.typesPort_iff_typedLetters st _ hsortR hlo hdual hsd hmate P j b _ _] at hty
    intro u hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    have hk' : k < (decoWordAt P' j' b).length := by rw [length_typedDecoWordAt] at hk; exact hk
    have hkP : k < (decoWordAt P j b).length := by omega
    have hu0 := hty _ (List.getElem_mem (l := typedDecoWordAt T lo tl (decoWordAt P j b) l)
      (by rw [length_typedDecoWordAt]; exact hkP))
    rw [CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) _ _ k hk']
    rw [CutGraph.getElem_typedDecoWordAt (T := T) (lo := lo) (tl := tl) _ _ k hkP] at hu0
    have h1 := hwk k hkP hk'
    have h2 := (hlab k hkP hk').1
    show RT.letterSort (T.lo ((st' (decoWordAt P' j' b)[k].2.1).1 * ((pv' m').right *
        (((decoWordAt P' j' b)[k].2.2).map fun h => (pv' h).right).prod)⁻¹) (st' (decoWordAt P' j' b)[k].2.1).2) =
      RT.letterSort (loT (tl (decoWordAt P' j' b)[k].1 (wordPerm T.σ ((((decoWordAt P' j' b).take k).map Prod.fst).map lo) * l)))
    rw [hright k hkP hk', h1, h2, hpre k]
    exact hu0
  refine ⟨hty', ?_⟩
  obtain ⟨hd, hWl, hWk⟩ := den_ref_facts_at hτ lo tl loT D₀ un hcount hmate hdual P pv κ j m b l
  obtain ⟨hd', hWl', hWk'⟩ := den_ref_facts_at hτ lo tl loT D₀' un hcount hmate hdual P' pv' κ' j' m' b l
  -- the selected letter of a typed letter, untyped
  have key : ∀ (t t' : DecoLetter), t ∈ typedDecoPortWord T lo tl P j b l →
      t' ∈ typedDecoPortWord T lo tl P' j' b l → t'.1 = t.1 → st' t'.2.1 = st t.2.1 →
      (∀ a, (D₀'.start t'.2.1 a).val = (D₀.start t.2.1 a).val) →
      pv' m' * decoPair hτ pv' P' t' = pv m * decoPair hτ pv P t →
      (⟨un ((tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ').selOf (pv' m').left t').1,
          finCongr (hun _) ((tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ').selOf (pv' m').left t').2⟩ :
          Σ a : Fin R₀.letters, Fin (R₀.readerCount a)) =
        ⟨un ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).1,
          finCongr (hun _) ((tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ).selOf (pv m).left t).2⟩ := by
    intro t t' ht ht' h1 hst hD hV
    obtain ⟨is, his, hslot⟩ := selOf_typesPort hτ st hpos hlo hdual hsd D₀ un hcount P pv κ hκ j b l m hty t ht
    obtain ⟨is', his', hslot'⟩ := selOf_typesPort hτ st' hpos hlo hdual hsd D₀' un hcount P' pv' κ' hκ' j' b l m'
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
  have hk : k < (decoWordAt P j b).length := by simpa [hWl] using h₂
  have hk' : k < (decoWordAt P' j' b).length := by simpa [hWl'] using h₁
  rw [List.getElem_map, List.getElem_map]
  obtain ⟨hE, hD⟩ := hWk k hk
  obtain ⟨hE', hD'⟩ := hWk' k hk'
  have h1 := hwk k hk hk'
  obtain ⟨hst, hstart⟩ := hlab k hk hk'
  have e2 : ((typedDecoPortWord T lo tl P j b l)[k]'(by rw [hWl]; exact hk)).2.1 = (decoWordAt P j b)[k].2.1 := by
    have a := congrArg Prod.snd hE; simpa [DecoLetter.erase] using a
  have e2' : ((typedDecoPortWord T lo tl P' j' b l)[k]'(by rw [hWl']; exact hk')).2.1 = (decoWordAt P' j' b)[k].2.1 := by
    have a := congrArg Prod.snd hE'; simpa [DecoLetter.erase] using a
  refine key _ _ (List.getElem_mem _) (List.getElem_mem _) ?_ ?_ ?_ ?_
  · have a := congrArg Prod.fst hE; have b := congrArg Prod.fst hE'
    simp only [DecoLetter.erase] at a b
    rw [a, b, h1, hpre k]
  · rw [e2, e2', hst]
  · intro a; rw [e2, e2']; exact hstart a
  · rw [hD, hD', hv k hk hk']

/-! ## Terms read alike -/

variable (T) in
/-- **Two terms read alike from a lift**, the second over a second decorated program: equal explicit words,
references in the same orientation agreeing by `RefOK` at the lift they are read from, and concatenations of terms read
alike, the second parts from the lift after the letters of the first. -/
def SelPairAt (RefOK : ℕ → ℕ → ℕ → ℕ → Bool → H → Prop) (P : DecoProgram) :
    DecoSel R₀ ℕ → DecoSel R₀ ℕ → H → Prop
  | .lit s', .lit s, _ => s' = s
  | .ref j' m' b', .ref j m b, l => b' = b ∧ RefOK j' m' j m b l
  | .cat x' y', .cat x y, l => SelPairAt RefOK P x' x l ∧
      SelPairAt RefOK P y' y (wordPerm T.σ (decoSelLetters lo P x) * l)
  | _, _, _ => False

theorem decoSelLetters_map {G G' : Type} (P : DecoProgram) (f : G → G') :
    ∀ σ : DecoSel R₀ G, decoSelLetters lo P (σ.map f) = decoSelLetters lo P σ
  | .lit _ => rfl
  | .ref _ _ _ => rfl
  | .cat x y => by simp only [DecoSel.map, decoSelLetters, decoSelLetters_map P f x, decoSelLetters_map P f y]
  | .dupRef _ _ _ _ => rfl

theorem decoSelLetters_pairAt {RefOK : ℕ → ℕ → ℕ → ℕ → Bool → H → Prop} (P P' : DecoProgram)
    (hw : ∀ j' m' j m b l, RefOK j' m' j m b l → (decoWordAt P' j' b).map Prod.fst = (decoWordAt P j b).map Prod.fst) :
    ∀ (σ' σ : DecoSel R₀ ℕ) (l : H), SelPairAt T lo RefOK P σ' σ l →
      decoSelLetters lo P' σ' = decoSelLetters lo P σ
  | .lit _, .lit _, _, h => by simp only [SelPairAt] at h; subst h; rfl
  | .ref j' m' b', .ref j m b, l, h => by
      obtain ⟨rfl, h⟩ := h
      simp only [decoSelLetters, hw _ _ _ _ _ _ h]
  | .cat x' y', .cat x y, l, h => by
      simp only [decoSelLetters, decoSelLetters_pairAt P P' hw x' x l h.1, decoSelLetters_pairAt P P' hw y' y _ h.2]
  | .lit _, .ref _ _ _, _, h | .lit _, .cat _ _, _, h | .lit _, .dupRef _ _ _ _, _, h
  | .ref _ _ _, .lit _, _, h | .ref _ _ _, .cat _ _, _, h | .ref _ _ _, .dupRef _ _ _ _, _, h
  | .cat _ _, .lit _, _, h | .cat _ _, .ref _ _ _, _, h | .cat _ _, .dupRef _ _ _ _, _, h
  | .dupRef _ _ _ _, _, _, h => by simp [SelPairAt] at h

/-- **Two terms read alike have the same untyped selected word**, every pair of references reading the same letters
with the same starts and the same values of the member and the decorations, the port of the first typed. -/
theorem untypeSel_den_pairAt (hpos : ∀ a, 0 < R₀.readerCount a) (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
    (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
    (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))
    (st' : ℕ × ℕ → H × Fin R₀.letters) (D₀' : DecoReading R₀)
    (P P' : DecoProgram) (pv pv' : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (κ κ' : ℕ → H)
    (hκ : ∀ i v, TypesNode T lo st (fun h => (pv h).right) P i v → TypesNode T lo st (fun h => (pv h).right) P i (κ i))
    (hκ' : ∀ i v, TypesNode T lo st' (fun h => (pv' h).right) P' i v →
      TypesNode T lo st' (fun h => (pv' h).right) P' i (κ' i))
    (RefOK : ℕ → ℕ → ℕ → ℕ → Bool → H → Prop)
    (hRef : ∀ j' m' j m b l, RefOK j' m' j m b l →
      (decoWordAt P' j' b).map Prod.fst = (decoWordAt P j b).map Prod.fst ∧
      (∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
        st' (decoWordAt P' j' b)[k].2.1 = st (decoWordAt P j b)[k].2.1 ∧
          ∀ a, (D₀'.start (decoWordAt P' j' b)[k].2.1 a).val = (D₀.start (decoWordAt P j b)[k].2.1 a).val) ∧
      (∀ k (hk : k < (decoWordAt P j b).length) (hk' : k < (decoWordAt P' j' b).length),
        pv' m' * decoPairU hτ.act hτ.mul pv' (decoWordAt P' j' b)[k] =
          pv m * decoPairU hτ.act hτ.mul pv (decoWordAt P j b)[k]) ∧
      TypesPort T lo st (fun h => (pv h).right) P (j, b) (l * (pv m).right)) :
    ∀ (σ' σ : DecoSel R₀ ℕ) (l : H), SelPairAt T lo RefOK P σ' σ l →
      untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P')
          (tdReading D₀' loT un hcount (fun h => (pv' h).left) P' act κ')
          (typedSelZ T lo hreaders P' (σ'.map fun m => (pv' m).left) l)) =
        untypeSel R₀.readerCount un hun (DecoSel.den (typedDecoProgram T lo tl P)
          (tdReading D₀ loT un hcount (fun h => (pv h).left) P act κ)
          (typedSelZ T lo hreaders P (σ.map fun m => (pv m).left) l))
  | .lit _, .lit _, _, h => by simp only [SelPairAt] at h; subst h; rfl
  | .ref j' m' b', .ref j m b, l, h => by
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hw, hlab, hv, hty⟩ := hRef _ _ _ _ _ _ h
      exact (untypeSel_den_ref_eq_at hτ lo tl loT st D₀ un hcount hun hpos hlo hmate hdual hsd st' D₀' P P' pv pv'
        κ κ' hκ hκ' j j' m m' _ l hw hlab hv hty).2
  | .cat x' y', .cat x y, l, h => by
      have hlet := decoSelLetters_pairAt (T := T) lo P P' (fun _ _ _ _ _ _ hr => (hRef _ _ _ _ _ _ hr).1) x' x l h.1
      simp only [DecoSel.map, typedSelZ, DecoSel.den, untypeSel_append, decoSelLetters_map, hlet]
      rw [untypeSel_den_pairAt hpos hlo hmate hdual hsd st' D₀' P P' pv pv' κ κ' hκ hκ' RefOK hRef x' x l h.1,
        untypeSel_den_pairAt hpos hlo hmate hdual hsd st' D₀' P P' pv pv' κ κ' hκ hκ' RefOK hRef y' y _ h.2]
  | .lit _, .ref _ _ _, _, h | .lit _, .cat _ _, _, h | .lit _, .dupRef _ _ _ _, _, h
  | .ref _ _ _, .lit _, _, h | .ref _ _ _, .cat _ _, _, h | .ref _ _ _, .dupRef _ _ _ _, _, h
  | .cat _ _, .lit _, _, h | .cat _ _, .ref _ _ _, _, h | .cat _ _, .dupRef _ _ _ _, _, h
  | .dupRef _ _ _ _, _, _, h => by simp [SelPairAt] at h

end SymPlGH.Paper.Section14Record
