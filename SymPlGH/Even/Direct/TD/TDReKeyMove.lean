module

public import SymPlGH.Even.Direct.TD.TDKeyedTerms

/-!
# The typed copies of a node at shifted lifts, and the cuts of shifted references

Lemma 14.37 (a tensor `f (x) f'` reads the second child at `c` and the first at
`w(c)`, `w` the block bijection of the output word of `f'`, the input word of `f` being read at the positions
moved by the
list of the second branch), Lemma 14.34 (the cuts along one path) and Lemma 14.36, read in the labelled frame of
Lemmas 14.24, 14.34 and 14.37 (in a tensor the second arm is moved through the first by its passage, and the
stored list stays constant through a word).

The typed copy of a node at the lift `ν * c` reads the same untyped selected word as the copy at `ν` when its member is
moved by the twist `c⁻¹` (`untypeSel_den_shift`): the letters of the two copies correspond one to one, at the lifts
shifted by `c`, with the decorations of the copies at the shifted lifts (`typedDecoWord_shift`), whose values are moved
by `c⁻¹` (`typedDecoVal_shift`), and a slot permutation moved by `c⁻¹` reads at the shifted sort what it reads at the
sort (`val_act_letterSort`, `act_shift_congr`).

The cuts of a reference along one path of the typed program commute with the shift (`refTake_shift`,
`refDrop_shift`): the cut of the copy at the shifted lift, with the member moved by `c⁻¹`, is the cut of the copy with
every reference shifted in the same way (`shiftTerm`); a concatenation shifts both parts, a dual its word, and a
decoration multiplies the member by the decoration of the shifted copy, the decoration moved by `c⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Shifted addresses -/

section Addr

variable {H : Type} [Group H] [Fintype H]

/-- **The address of the typed copy of the same node at the lift shifted by `c`** (the empty address kept). -/
def shiftAddr (c : H) (a : ℕ) : ℕ := if a = 0 then 0 else typedAddr ((a - 1) / Fintype.card H) (addrLift H a * c)

/-- Shifting a typed address multiplies its lift by `c`. -/
theorem shiftAddr_typedAddr (c : H) (i : ℕ) (l : H) : shiftAddr c (typedAddr i l) = typedAddr i (l * c) := by
  unfold shiftAddr
  rw [ite_eq_right (Nat.pos_iff_ne_zero.mp (typedAddr_pos i l)), typedAddr_div, addrLift_typedAddr]

/-- Shifting address zero gives zero. -/
theorem shiftAddr_zero (c : H) : shiftAddr c 0 = 0 := by simp [shiftAddr]

end Addr

/-- Two elements of a sigma type of finite types with equal first components and equal values are equal. -/
theorem sigma_fin_ext {α : Type} {r : α → ℕ} {x y : Σ a, Fin (r a)} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) :
    x = y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  dsimp only at h1 h2
  subst h1
  rw [Fin.ext h2]

/-- In a list related to another one, every member has a related member. -/
theorem List.Forall₂.exists_of_mem_left {α β : Type} {Rel : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ Rel l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, Rel a b
  | _, _, .nil, _, ha => absurd ha List.not_mem_nil
  | _, _, .cons h hs, a, ha => by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨b, hb, hab⟩ := List.Forall₂.exists_of_mem_left hs a ha
        exact ⟨b, List.mem_cons_of_mem _ hb, hab⟩

/-! ## The typed copies at shifted lifts -/

section Shift

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l)) (P : DecoProgram)

/-- **The letters of two typed copies correspond**, the second at the lift shifted by `c`: the same untyped letter at
the shifted lift, the same label, the decorations at the shifted copies. -/
def ShiftRel (c : H) (t' t : DecoLetter) : Prop :=
  ∃ x l', t.1 = tl x l' ∧ t'.1 = tl x (l' * c) ∧ t'.2.1 = t.2.1 ∧ t'.2.2 = t.2.2.map (shiftAddr c) ∧
    ∀ a ∈ t.2.2, 1 ≤ a

include hdual in
/-- Shift-related letters have shift-related duals. -/
theorem ShiftRel.dual {c : H} {t' t : DecoLetter} (h : ShiftRel tl c t' t) :
    ShiftRel tl c (DecoLetter.dual t') (DecoLetter.dual t) := by
  obtain ⟨x, l', h1, h2, h3, h4, h5⟩ := h
  refine ⟨dualLetter x, T.σ (lo x) * l', ?_, ?_, h3, h4, h5⟩
  · change dualLetter t.1 = _
    rw [h1, hdual]
  · change dualLetter t'.1 = _
    rw [h2, mul_assoc, hdual]

include hdual in
/-- **The typed word of a node at the lift shifted by `c` corresponds letter by letter to the typed word at the
lift** (Lemma 13.25): a concatenation reads its second part at the lift after the first, a dual its word at the lift
before it, and a decoration decorates by its own copy, all shifted by `c`. -/
theorem typedDecoWord_shift (c : H) : ∀ (i : ℕ) (l : H),
    List.Forall₂ (ShiftRel tl c) (typedDecoWord T lo tl P i (l * c)) (typedDecoWord T lo tl P i l) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro l
  rw [typedDecoWord, typedDecoWord]
  rcases hn : P.node i with _ | p | ⟨j, k⟩ | j | ⟨h, j⟩
  · exact .nil
  · exact .cons ⟨p.1, l, rfl, rfl, rfl, rfl, fun a ha => absurd ha List.not_mem_nil⟩ .nil
  · dsimp only
    refine List.rel_append ?_ ?_
    · by_cases hj : j < i
      · simp only [hj, ↓reduceDIte]
        exact ih j hj l
      · simp only [hj, ↓reduceDIte]
        exact .nil
    · by_cases hk : k < i
      · simp only [hk, ↓reduceDIte]
        rw [← mul_assoc]
        exact ih k hk _
      · simp only [hk, ↓reduceDIte]
        exact .nil
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      rw [← mul_assoc]
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      refine List.forall₂_reverse_iff.mpr ((ih j hj _).imp fun _ _ h => ?_)
      exact ShiftRel.dual lo tl hdual h
    · simp only [hj, ↓reduceDIte]
      exact .nil
  · dsimp only
    by_cases hj : j < i
    · simp only [hj, ↓reduceDIte]
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ((ih j hj l).imp fun t' t h => ?_))
      obtain ⟨x, l', h1, h2, h3, h4, h5⟩ := h
      refine ⟨x, l', h1, h2, h3, ?_, ?_⟩
      · change typedAddr i (l * c) :: t'.2.2 = (typedAddr i l :: t.2.2).map (shiftAddr c)
        rw [List.map_cons, shiftAddr_typedAddr, h4]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact typedAddr_pos i l
        · exact h5 a ha
    · simp only [hj, ↓reduceDIte]
      exact .nil

end Shift

section Values

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)

include hτ in
/-- **The decoration of the copy of a node at the shifted lift is the decoration moved by the inverse twist**
(Lemma 14.37 at the typed datum: the copy at the lift `l` reads its decoration at the twist `l⁻¹ κ_i`). -/
theorem typedDecoVal_shift (vals : ℕ → RT.Perms) (P : DecoProgram) (κ : ℕ → H) (c : H) {a : ℕ} (ha : 1 ≤ a) :
    typedDecoVal vals P act κ (shiftAddr c a) = act c⁻¹ (typedDecoVal vals P act κ a) := by
  obtain ⟨i, l, rfl⟩ : ∃ (i : ℕ) (l : H), a = typedAddr i l := ⟨_, _, (typedAddr_addrLift (H := H) ha).symm⟩
  rw [shiftAddr_typedAddr]
  unfold typedDecoVal
  rw [typedAddr_div, typedAddr_div, liftOfIdx_typedAddr, liftOfIdx_typedAddr]
  split
  · rw [act_act_of hτ.act hτ.mul, mul_inv_rev, mul_assoc]
  · exact ((actHom hτ.act hτ.mul c⁻¹).map_one).symm

end Values

/-! ## The untyped word of a shifted copy -/

section Den

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hun : ∀ x, RT.readerCount x = readers (untyped x)) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

include hτ hunlo hlo in
/-- **A letter of the shifted copy read with the member moved by the inverse twist is the letter of the copy**, as an
untyped selected letter. -/
theorem untype_selOf_shift [RT.PrincipalReaders] (c : H) (k : RT.Perms) {t' t : DecoLetter} (h : ShiftRel tl c t' t) :
    (⟨untyped ((tdReading D₀ loT untyped hcount vals P act κ).selOf (act c⁻¹ k) t').1,
        finCongr (hun _) ((tdReading D₀ loT untyped hcount vals P act κ).selOf (act c⁻¹ k) t').2⟩ :
      Σ a : Fin R₀.letters, Fin (readers a)) =
      ⟨untyped ((tdReading D₀ loT untyped hcount vals P act κ).selOf k t).1,
        finCongr (hun _) ((tdReading D₀ loT untyped hcount vals P act κ).selOf k t).2⟩ := by
  obtain ⟨x, l', h1, h2, h3, h4, h5⟩ := h
  have e1 : loT t.1 = T.lo l' (lo x) := by rw [h1, hlo]
  have e2 : loT t'.1 = T.lo (l' * c) (lo x) := by rw [h2, hlo]
  have hp : (t'.2.2.map (typedDecoVal vals P act κ)).prod =
      act c⁻¹ (t.2.2.map (typedDecoVal vals P act κ)).prod := by
    rw [h4, List.map_map]
    have hm : (t.2.2.map (typedDecoVal vals P act κ ∘ shiftAddr c)) =
        (t.2.2.map ((actHom hτ.act hτ.mul c⁻¹) ∘ typedDecoVal vals P act κ)) :=
      List.map_congr_left fun a ha => typedDecoVal_shift hτ vals P κ c (h5 a ha)
    rw [hm, ← List.map_map, ← map_list_prod]
    rfl
  refine sigma_fin_ext ?_ ?_
  · change untyped (loT t'.1) = untyped (loT t.1)
    rw [e1, e2, hunlo, hunlo]
  · change (RT.readerAct (act c⁻¹ k * (t'.2.2.map (typedDecoVal vals P act κ)).prod) (loT t'.1)
        (Fin.cast (hcount (loT t'.1)) (D₀.start t'.2.1 (untyped (loT t'.1)))) : ℕ) =
      (RT.readerAct (k * (t.2.2.map (typedDecoVal vals P act κ)).prod) (loT t.1)
        (Fin.cast (hcount (loT t.1)) (D₀.start t.2.1 (untyped (loT t.1)))) : ℕ)
    rw [RecordDatum.readerAct_val, RecordDatum.readerAct_val, hp, ← act_mul_of hτ.act]
    set g := k * (t.2.2.map (typedDecoVal vals P act κ)).prod
    have hs : RT.letterSort (loT t'.1) = RT.letterSort (T.lo (l' * c) (lo x)) := by rw [e2]
    rw [val_perm_congr _ hs _ (Fin.cast (congrArg RT.slots hs) (RT.readerSlot (loT t'.1)
      (Fin.cast (hcount (loT t'.1)) (D₀.start t'.2.1 (untyped (loT t'.1)))))) (by simp)]
    rw [val_act_letterSort hτ c⁻¹ g (l' * c) (lo x), inv_inv, mul_inv_cancel_right]
    have hs' : RT.letterSort (T.lo l' (lo x)) = RT.letterSort (loT t.1) := by rw [e1]
    refine val_perm_congr _ hs' _ _ ?_
    simp only [Fin.val_cast, RecordDatum.readerSlot_val, h3]
    rw [e1, e2, hunlo, hunlo]

include hτ hunlo hlo hdual in
/-- **The typed copy of a node at the lift shifted by `c`, read with the member moved by `c⁻¹`, reads the untyped
selected word of the copy at the lift** (Lemma 13.25). -/
theorem untypeSel_den_shift [RT.PrincipalReaders] (c : H) (i : ℕ) (μ : H) (k : RT.Perms) (b : Bool) :
    untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount vals P act κ) (.ref (typedAddr i (μ * c)) (act c⁻¹ k) b)) =
      untypeSel readers untyped hun (DecoSel.den (typedDecoProgram T lo tl P)
        (tdReading D₀ loT untyped hcount vals P act κ) (.ref (typedAddr i μ) k b)) := by
  have hrel : List.Forall₂ (ShiftRel tl c) (decoWordAt (typedDecoProgram T lo tl P) (typedAddr i (μ * c)) b)
      (decoWordAt (typedDecoProgram T lo tl P) (typedAddr i μ) b) := by
    have hw := typedDecoWord_shift lo tl hdual P c i μ
    cases b
    · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, word_typedDecoProgram]
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      exact List.forall₂_reverse_iff.mpr (hw.imp fun _ _ h => ShiftRel.dual lo tl hdual h)
    · simp only [decoWordAt, ↓reduceIte, word_typedDecoProgram]
      exact hw
  simp only [DecoSel.den, untypeSel, List.map_map]
  have heq : List.Forall₂ (fun a b : Σ a : Fin R₀.letters, Fin (readers a) => a = b) _ _ :=
    List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (hrel.imp fun t' t h =>
      untype_selOf_shift lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo c k h))
  rw [List.forall₂_eq_eq_eq] at heq
  exact heq

include hτ hlo in
/-- **A slot permutation moved by the inverse twist reads at the sort of a shifted letter what it reads at the sort of
the letter**: so two permutations agreeing at the sort of a letter, moved by `c⁻¹`, agree at the sort of the shifted
letter. -/
theorem act_shift_congr [RT.PrincipalReaders] (c : H) {m m' : RT.Perms} {t' t : DecoLetter} (h : ShiftRel tl c t' t)
    (hm : m (RT.letterSort (loT t.1)) = m' (RT.letterSort (loT t.1))) :
    (act c⁻¹ m) (RT.letterSort (loT t'.1)) = (act c⁻¹ m') (RT.letterSort (loT t'.1)) := by
  obtain ⟨x, l', h1, h2, -, -, -⟩ := h
  have e1 : loT t.1 = T.lo l' (lo x) := by rw [h1, hlo]
  have e2 : loT t'.1 = T.lo (l' * c) (lo x) := by rw [h2, hlo]
  have hs : RT.letterSort (loT t'.1) = RT.letterSort (T.lo (l' * c) (lo x)) := by rw [e2]
  have hm' : m (RT.letterSort (T.lo l' (lo x))) = m' (RT.letterSort (T.lo l' (lo x))) := by rw [← e1]; exact hm
  refine Equiv.ext fun j => Fin.ext ?_
  have key : ∀ g : RT.Perms, ((act c⁻¹ g) (RT.letterSort (loT t'.1)) j).val =
      ((act c⁻¹ g) (RT.letterSort (T.lo (l' * c) (lo x))) (Fin.cast (congrArg RT.slots hs) j)).val :=
    fun g => val_perm_congr _ hs _ _ (by simp)
  rw [key m, key m', val_act_letterSort hτ c⁻¹ m (l' * c) (lo x), val_act_letterSort hτ c⁻¹ m' (l' * c) (lo x)]
  rw [inv_inv, mul_inv_cancel_right, hm']

end Den

/-! ## The cuts of shifted references -/

section Commute

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (P : DecoProgram) (D₀ : DecoReading R₀) (untyped : Fin RT.letters → Fin R₀.letters)
  (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (κ : ℕ → H)
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹)
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))

variable (act) in
/-- **A term with every reference shifted by `c`**: the reference to the copy of the same node at the lift shifted by
`c`, with its member moved by `c⁻¹`. -/
def shiftTerm (c : H) : DecoSel RT RT.Perms → DecoSel RT RT.Perms
  | .lit s => .lit s
  | .ref a m b => .ref (shiftAddr c a) (act c⁻¹ m) b
  | .cat x y => .cat (shiftTerm c x) (shiftTerm c y)
  | .dupRef s a m b => .dupRef s a m b

include hmate hdual in
/-- A shifted address has the length of the address. -/
theorem len_shiftAddr (c : H) (a : ℕ) :
    (typedDecoProgram T lo tl P).len (shiftAddr c a) = (typedDecoProgram T lo tl P).len a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [shiftAddr_zero]
  · obtain ⟨i, l, rfl⟩ : ∃ (i : ℕ) (l : H), a = typedAddr i l := ⟨_, _, (typedAddr_addrLift (H := H) ha).symm⟩
    rw [shiftAddr_typedAddr, len_typedAddr_deco T lo tl P hmate hdual, len_typedAddr_deco T lo tl P hmate hdual]

include hmate hdual in
/-- **Pruning commutes with the shift.** -/
theorem pruneSel_shiftTerm (c : H) : ∀ σ : DecoSel RT RT.Perms,
    pruneSel (typedDecoProgram T lo tl P) (shiftTerm act c σ) =
      shiftTerm act c (pruneSel (typedDecoProgram T lo tl P) σ)
  | .lit _ => rfl
  | .ref a m b => by
      rw [shiftTerm, pruneSel_ref, pruneSel_ref, len_shiftAddr lo tl P hmate hdual]
      split_ifs <;> rfl
  | .cat x y => by
      simp only [shiftTerm, pruneSel]
      rw [pruneSel_shiftTerm c x, pruneSel_shiftTerm c y]
  | .dupRef _ _ _ _ => rfl

include hτ hmate hdual in
/-- **The prefix of the copy at the shifted lift is the shifted prefix** (Lemmas 14.24 and 14.34): along one path of
the typed program, the copy at the lift `μ * c` read with the member moved by `c⁻¹`. -/
theorem refTake_shift (c : H) : ∀ (i : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) (μ : H),
    DecoSel.refTake (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
        (typedAddr i (μ * c)) (act c⁻¹ m) b k =
      shiftTerm act c (DecoSel.refTake (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
        (typedAddr i μ) m b k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro m b k μ
  have child : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (k' : ℕ),
      DecoSel.refTake (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
          (if j < i then typedAddr j (μ' * c) else 0) (act c⁻¹ m') b' k' =
        shiftTerm act c (DecoSel.refTake (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
          (if j < i then typedAddr j μ' else 0) m' b' k') := by
    intro j μ' b' m' k'
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact ih j hj m' b' k' μ'
    · rw [ite_eq_right hj, ite_eq_right hj]
      conv_lhs => rw [DecoSel.refTake]
      conv_rhs => rw [DecoSel.refTake]
      rw [len_typed_zero T lo tl P, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
      simp only [shiftTerm, shiftAddr_zero]
  have refChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms),
      (DecoSel.ref (if j < i then typedAddr j (μ' * c) else 0) (act c⁻¹ m') b' : DecoSel RT RT.Perms) =
        shiftTerm act c (.ref (if j < i then typedAddr j μ' else 0) m' b') := by
    intro j μ' b' m'
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj]
      simp only [shiftTerm, shiftAddr_typedAddr]
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [shiftTerm, shiftAddr_zero]
  conv_lhs => rw [DecoSel.refTake]
  conv_rhs => rw [DecoSel.refTake]
  rw [len_typedAddr_deco T lo tl P hmate hdual, len_typedAddr_deco T lo tl P hmate hdual]
  by_cases hlen : P.len i ≤ k
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    simp only [shiftTerm, shiftAddr_typedAddr]
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    have hi : i < P.length := by
      by_contra hi
      exact hlen (by
        unfold DecoProgram.len
        rw [DecoProgram.word_of_length_le P (Nat.le_of_not_lt hi)]
        simp)
    have hnode := node_typedDecoProgram_addr T lo tl hi μ
    have hnode' := node_typedDecoProgram_addr T lo tl hi (μ * c)
    unfold typedDecoNode at hnode hnode'
    rcases hn : P.node i with _ | p | ⟨j, j'⟩ | j | ⟨h, j⟩ <;> rw [hn] at hnode hnode' <;>
      dsimp only at hnode hnode' <;> rw [hnode, hnode']
    · rfl
    · rfl
    · have h1 : ∀ ν : H, (if j < i then typedAddr j ν else 0) < typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν ν
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      have h2 : ∀ ν : H, (if j' < i then typedAddr j' (wordPerm T.σ ((decoWordBefore P i j).map lo) * ν) else 0) <
          typedAddr i ν := fun ν => by
        by_cases hj' : j' < i
        · rw [ite_eq_left hj']
          exact typedAddr_lt hj' ν _
        · rw [ite_eq_right hj']
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (h1 (μ * c)), dite_eq_left (h2 (μ * c)), dite_eq_left (h1 μ), dite_eq_left (h2 μ)]
      have e : wordPerm T.σ ((decoWordBefore P i j).map lo) * (μ * c) =
          wordPerm T.σ ((decoWordBefore P i j).map lo) * μ * c := (mul_assoc _ _ _).symm
      rw [e]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j' _ false, len_child T lo tl P hmate hdual i j' _ false]
        by_cases hk : k ≤ (childLetters lo P i j' false).length
        · rw [ite_eq_left hk, ite_eq_left hk]
          exact child j' _ false m k
        · rw [ite_eq_right hk, ite_eq_right hk]
          change DecoSel.cat _ _ = DecoSel.cat (shiftTerm act c _) (shiftTerm act c _)
          rw [refChild j' _ false m, child j μ false m _]
      · simp only [↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j _ true, len_child T lo tl P hmate hdual i j _ true]
        by_cases hk : k ≤ (childLetters lo P i j true).length
        · rw [ite_eq_left hk, ite_eq_left hk]
          exact child j μ true m k
        · rw [ite_eq_right hk, ite_eq_right hk]
          change DecoSel.cat _ _ = DecoSel.cat (shiftTerm act c _) (shiftTerm act c _)
          rw [refChild j μ true m, child j' _ true m _]
    · have hc : ∀ ν : H,
          (if j < i then typedAddr j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * ν) else 0) <
            typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν _
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (hc (μ * c)), dite_eq_left (hc μ), ← mul_assoc]
      exact child j _ (!b) m k
    · have hc : ∀ ν : H, (if j < i then typedAddr j ν else 0) < typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν ν
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (hc (μ * c)), dite_eq_left (hc μ)]
      have hv : (tdReading D₀ loT untyped hcount vals P act κ).decoVal (typedAddr i (μ * c)) =
          act c⁻¹ ((tdReading D₀ loT untyped hcount vals P act κ).decoVal (typedAddr i μ)) := by
        change typedDecoVal vals P act κ (typedAddr i (μ * c)) = act c⁻¹ (typedDecoVal vals P act κ (typedAddr i μ))
        rw [← shiftAddr_typedAddr]
        exact typedDecoVal_shift hτ vals P κ c (typedAddr_pos i μ)
      rw [hv, ← act_mul_of hτ.act]
      exact child j μ b _ k

include hτ hmate hdual in
/-- **The suffix of the copy at the shifted lift is the shifted suffix** (Lemmas 14.24 and 14.34). -/
theorem refDrop_shift (c : H) : ∀ (i : ℕ) (m : RT.Perms) (b : Bool) (k : ℕ) (μ : H),
    DecoSel.refDrop (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
        (typedAddr i (μ * c)) (act c⁻¹ m) b k =
      shiftTerm act c (DecoSel.refDrop (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
        (typedAddr i μ) m b k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro m b k μ
  have child : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms) (k' : ℕ),
      DecoSel.refDrop (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
          (if j < i then typedAddr j (μ' * c) else 0) (act c⁻¹ m') b' k' =
        shiftTerm act c (DecoSel.refDrop (typedDecoProgram T lo tl P) (tdReading D₀ loT untyped hcount vals P act κ)
          (if j < i then typedAddr j μ' else 0) m' b' k') := by
    intro j μ' b' m' k'
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj]
      exact ih j hj m' b' k' μ'
    · rw [ite_eq_right hj, ite_eq_right hj]
      conv_lhs => rw [DecoSel.refDrop]
      conv_rhs => rw [DecoSel.refDrop]
      rw [len_typed_zero T lo tl P]
      by_cases hk : k' = 0
      · rw [ite_eq_left hk, ite_eq_left hk]
        simp only [shiftTerm, shiftAddr_zero]
      · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
        rfl
  have refChild : ∀ (j : ℕ) (μ' : H) (b' : Bool) (m' : RT.Perms),
      (DecoSel.ref (if j < i then typedAddr j (μ' * c) else 0) (act c⁻¹ m') b' : DecoSel RT RT.Perms) =
        shiftTerm act c (.ref (if j < i then typedAddr j μ' else 0) m' b') := by
    intro j μ' b' m'
    by_cases hj : j < i
    · rw [ite_eq_left hj, ite_eq_left hj]
      simp only [shiftTerm, shiftAddr_typedAddr]
    · rw [ite_eq_right hj, ite_eq_right hj]
      simp only [shiftTerm, shiftAddr_zero]
  conv_lhs => rw [DecoSel.refDrop]
  conv_rhs => rw [DecoSel.refDrop]
  rw [len_typedAddr_deco T lo tl P hmate hdual, len_typedAddr_deco T lo tl P hmate hdual]
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0, ite_eq_left hk0]
    simp only [shiftTerm, shiftAddr_typedAddr]
  rw [ite_eq_right hk0, ite_eq_right hk0]
  by_cases hlen : P.len i ≤ k
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    rfl
  · rw [ite_eq_right hlen, ite_eq_right hlen]
    have hi : i < P.length := by
      by_contra hi
      exact hlen (by
        unfold DecoProgram.len
        rw [DecoProgram.word_of_length_le P (Nat.le_of_not_lt hi)]
        simp)
    have hnode := node_typedDecoProgram_addr T lo tl hi μ
    have hnode' := node_typedDecoProgram_addr T lo tl hi (μ * c)
    unfold typedDecoNode at hnode hnode'
    rcases hn : P.node i with _ | p | ⟨j, j'⟩ | j | ⟨h, j⟩ <;> rw [hn] at hnode hnode' <;>
      dsimp only at hnode hnode' <;> rw [hnode, hnode']
    · rfl
    · rfl
    · have h1 : ∀ ν : H, (if j < i then typedAddr j ν else 0) < typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν ν
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      have h2 : ∀ ν : H, (if j' < i then typedAddr j' (wordPerm T.σ ((decoWordBefore P i j).map lo) * ν) else 0) <
          typedAddr i ν := fun ν => by
        by_cases hj' : j' < i
        · rw [ite_eq_left hj']
          exact typedAddr_lt hj' ν _
        · rw [ite_eq_right hj']
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (h1 (μ * c)), dite_eq_left (h2 (μ * c)), dite_eq_left (h1 μ), dite_eq_left (h2 μ)]
      have e : wordPerm T.σ ((decoWordBefore P i j).map lo) * (μ * c) =
          wordPerm T.σ ((decoWordBefore P i j).map lo) * μ * c := (mul_assoc _ _ _).symm
      rw [e]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j' _ false, len_child T lo tl P hmate hdual i j' _ false]
        by_cases hk : (childLetters lo P i j' false).length ≤ k
        · rw [ite_eq_left hk, ite_eq_left hk]
          exact child j μ false m _
        · rw [ite_eq_right hk, ite_eq_right hk]
          change DecoSel.cat _ _ = DecoSel.cat (shiftTerm act c _) (shiftTerm act c _)
          rw [child j' _ false m k, refChild j μ false m]
      · simp only [↓reduceIte]
        rw [len_child T lo tl P hmate hdual i j _ true, len_child T lo tl P hmate hdual i j _ true]
        by_cases hk : (childLetters lo P i j true).length ≤ k
        · rw [ite_eq_left hk, ite_eq_left hk]
          exact child j' _ true m _
        · rw [ite_eq_right hk, ite_eq_right hk]
          change DecoSel.cat _ _ = DecoSel.cat (shiftTerm act c _) (shiftTerm act c _)
          rw [child j μ true m k, refChild j' _ true m]
    · have hc : ∀ ν : H,
          (if j < i then typedAddr j ((wordPerm T.σ (((P.word j).map Prod.fst).map lo))⁻¹ * ν) else 0) <
            typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν _
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (hc (μ * c)), dite_eq_left (hc μ), ← mul_assoc]
      exact child j _ (!b) m k
    · have hc : ∀ ν : H, (if j < i then typedAddr j ν else 0) < typedAddr i ν := fun ν => by
        by_cases hj : j < i
        · rw [ite_eq_left hj]
          exact typedAddr_lt hj ν ν
        · rw [ite_eq_right hj]
          exact typedAddr_pos i ν
      dsimp only
      rw [dite_eq_left (hc (μ * c)), dite_eq_left (hc μ)]
      have hv : (tdReading D₀ loT untyped hcount vals P act κ).decoVal (typedAddr i (μ * c)) =
          act c⁻¹ ((tdReading D₀ loT untyped hcount vals P act κ).decoVal (typedAddr i μ)) := by
        change typedDecoVal vals P act κ (typedAddr i (μ * c)) = act c⁻¹ (typedDecoVal vals P act κ (typedAddr i μ))
        rw [← shiftAddr_typedAddr]
        exact typedDecoVal_shift hτ vals P κ c (typedAddr_pos i μ)
      rw [hv, ← act_mul_of hτ.act]
      exact child j μ b _ k

end Commute

end SymPlGH.Record.Direct
