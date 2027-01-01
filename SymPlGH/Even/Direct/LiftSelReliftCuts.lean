module

public import SymPlGH.Even.Direct.LiftSelRelift
public import SymPlGH.Even.Direct.TD.TDReKeyMove
public import SymPlGH.Even.Direct.TermPar4Retype

/-!
# The cuts of the relifting algebra commute with its moves

Lemmas 14.34 and 14.37, at the typed datum, read in the labelled frame.

A reference retyped from a lift is the reference shifted by the twist from its start lift to the lift of its port
read there: the copy of its node at the shifted lift, with its member moved back by the twist. A pruned cut of a
reference has only references and empty explicit words (`RefOnly`) and keeps the lifts of its positions, so it is
retyped by the shift of its start lift (`retypeRef_pruneSel_shift`), and the cuts of the copy at the shifted lift are
the shifted cuts (`refTake_shift`, `refDrop_shift`). So retyping commutes with the pruned prefix
(`pruneSel_take_retypeRef`), and with the pruned suffix read at the lift after the prefix (`pruneSel_drop_retypeRef`),
and in the relifting algebra a cut of a moved term is the moved cut (`liftSelReliftTD_take_move`,
`liftSelReliftTD_drop_move`), the laws `take_move` and `drop_move` of the walk.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)

/-! ## Terms of references and empty words -/

section RefOnly

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A term of references and empty explicit words.** -/
def RefOnly : DecoSel R R.Perms → Prop
  | .lit s => s = []
  | .ref _ _ _ => True
  | .cat x y => RefOnly x ∧ RefOnly y
  | .dupRef _ _ _ _ => False

variable (P : DecoProgram) (D : DecoReading R)

/-- A prefix along one path of a program has only references and empty words. -/
theorem refOnly_refTake : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), RefOnly (DecoSel.refTake P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [DecoSel.refTake]
  split_ifs
  all_goals first
    | trivial
    | generalize P.node i = nd
      cases nd <;> dsimp only <;> (try split_ifs) <;> first
        | rfl
        | exact ih _ (by assumption) _ _ _
        | exact ⟨trivial, ih _ (by assumption) _ _ _⟩

/-- A suffix along one path of a program has only references and empty words. -/
theorem refOnly_refDrop : ∀ (i : ℕ) (g : R.Perms) (b : Bool) (n : ℕ), RefOnly (DecoSel.refDrop P D i g b n) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro g b n
  rw [DecoSel.refDrop]
  split_ifs
  all_goals first
    | trivial
    | generalize P.node i = nd
      cases nd <;> dsimp only <;> (try split_ifs) <;> first
        | rfl
        | exact ih _ (by assumption) _ _ _
        | exact ⟨ih _ (by assumption) _ _ _, trivial⟩

end RefOnly

/-! ## Retyping as a shift -/

section Shift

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
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hS : T.ActsOnSorts readers hreaders act)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DT" => tdReading D₀ loT untyped hcount vals P act κ
set_option quotPrecheck false in
local notation "ART" => liftSelReliftTD lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate hS

include hmate hdual hlo hunlo in
/-- **The twist of a retyped reference** from the copy of its node to the copy at the lift of its port read from `l`
is the twist from its start lift to `l`. -/
theorem addrLift_inv_portLiftAt {a : ℕ} (ha : 1 ≤ a) (b : Bool) (l : H) :
    (addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l = (refLift T untyped PT DT a b)⁻¹ * l := by
  have ea := typedAddr_addrLift (H := H) ha
  have hr : refLift T untyped PT DT a b = if b then addrLift H a else
      decoNodePerm T lo P ((a - 1) / Fintype.card H) * addrLift H a := by
    conv_lhs => rw [← ea]
    exact refLift_typedAddr T untyped lo tl P DT hmate hdual hlo hunlo _ _ b
  rw [hr]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, portLiftAt, decoNodePerm, portLetters, decoWordAt]
    group
  · simp only [↓reduceIte, portLiftAt]

include hmate hdual hlo hunlo in
/-- **A pruned term of references and empty words keeping the lifts of its positions from `s` is retyped from `l` by
the shift `s⁻¹ l`.** -/
theorem retypeRef_pruneSel_shift : ∀ (Y : DecoSel RT RT.Perms) (s l : H), RefOnly Y →
    LiftUniform T untyped PT DT s (pruneSel PT Y) →
    retypeRef T readers hreaders untyped hun act PT DT lo P l (pruneSel PT Y) =
      shiftTerm act (s⁻¹ * l) (pruneSel PT Y)
  | .lit t, _, _, h, _ => by
      change t = [] at h
      subst h
      rfl
  | .ref a m b, s, l, _, hu => by
      rw [pruneSel_ref] at hu ⊢
      split_ifs with h0
      · rfl
      · simp only [h0, ↓reduceIte] at hu
        change refLift T untyped PT DT a b = s at hu
        have ha : a ≠ 0 := fun h => h0 (by rw [h]; exact len_typed_zero T lo tl P)
        have ea := typedAddr_addrLift (H := H) (Nat.one_le_iff_ne_zero.mpr ha)
        have hc := addrLift_inv_portLiftAt (act := act) lo tl loT P D₀ untyped hcount vals κ hunlo hlo hdual hmate
          (Nat.one_le_iff_ne_zero.mpr ha) b l
        rw [hu] at hc
        simp only [retypeRef, shiftTerm, shiftAddr, ha, h0, or_self, ↓reduceIte, hc]
        congr 1
        rw [← hc, mul_inv_cancel_left]
  | .cat x y, s, l, h, hu => by
      simp only [pruneSel, retypeRef, shiftTerm] at hu ⊢
      rw [retypeRef_pruneSel_shift x s l h.1 hu.1,
        retypeRef_pruneSel_shift y _ _ h.2 hu.2,
        show (selPerm T untyped (DecoSel.den PT DT (pruneSel PT x)) * s)⁻¹ *
          (selPerm T untyped (DecoSel.den PT DT (pruneSel PT x)) * l) = s⁻¹ * l by group]
  | .dupRef _ _ _ _, _, _, h, _ => h.elim

include hτ hunlo hlo hdual in
/-- A retyped term has the length of the term. -/
theorem len_retypeRef [RT.PrincipalReaders] (l : H) (σ : DecoSel RT RT.Perms) (h : NoDupRef σ) :
    DecoSel.len PT (retypeRef T readers hreaders untyped hun act PT DT lo P l σ) = DecoSel.len PT σ := by
  have e := congrArg List.length
    (untypeSel_den_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual l σ h)
  simp only [untypeSel, List.length_map] at e
  rw [DecoSel.len_eq PT DT, DecoSel.len_eq PT DT σ, e]

include hτ hunlo hlo hdual hmate in
/-- **Retyping commutes with the pruned prefix** (Lemma 14.34). -/
theorem pruneSel_take_retypeRef [RT.PrincipalReaders] : ∀ (σ : DecoSel RT RT.Perms) (k : ℕ) (l : H), NoDupRef σ →
    pruneSel PT (DecoSel.take PT DT k (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      retypeRef T readers hreaders untyped hun act PT DT lo P l (pruneSel PT (DecoSel.take PT DT k σ))
  | .lit s, k, l, _ => by
      simp only [retypeRef, DecoSel.take, pruneSel]
      rw [LiftedLetters.take_selWord, untypeSel_take]
  | .ref a m b, k, l, _ => by
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · have h0 : (PT).len a = 0 := by
          rcases ha' with ha' | ha'
          · rw [ha']
            exact len_typed_zero T lo tl P
          · exact ha'
        simp only [retypeRef, ha', ↓reduceIte, DecoSel.take]
        rw [pruneSel_refTake_of_len DT h0]
        rfl
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        have ha1 := Nat.one_le_iff_ne_zero.mpr ha
        have ea := typedAddr_addrLift (H := H) ha1
        have hc := addrLift_inv_portLiftAt (act := act) lo tl loT P D₀ untyped hcount vals κ hunlo hlo hdual hmate
          ha1 b l
        simp only [retypeRef, ha', ↓reduceIte, DecoSel.take]
        have e := refTake_shift lo tl loT hτ P D₀ untyped hcount vals κ hmate hdual
          ((addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l) ((a - 1) / Fintype.card H) m b k
          (addrLift H a)
        rw [mul_inv_cancel_left] at e
        rw [e, ea,
          pruneSel_shiftTerm lo tl P hmate hdual, hc,
          retypeRef_pruneSel_shift lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate _ _ l
            (refOnly_refTake PT DT a m b k)
            (liftUniform_refTake_addr T untyped lo tl P DT hmate hdual hlo hunlo a m b k)]
  | .cat x y, k, l, h => by
      simp only [retypeRef, DecoSel.take, len_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
        l x h.1]
      split_ifs with hk
      · exact pruneSel_take_retypeRef x k l h.1
      · simp only [pruneSel, retypeRef]
        rw [pruneSel_retypeRef (hmate := hmate) (hdual := hdual) .., pruneSel_take_retypeRef y _ _ h.2, den_pruneSel]
  | .dupRef _ _ _ _, _, _, h => h.elim

include hτ hunlo hlo hdual hmate in
/-- **Retyping commutes with the pruned suffix** read at the lift after the prefix (Lemma 14.34). -/
theorem pruneSel_drop_retypeRef [RT.PrincipalReaders] : ∀ (σ : DecoSel RT RT.Perms) (k : ℕ) (l : H), NoDupRef σ →
    pruneSel PT (DecoSel.drop PT DT k (retypeRef T readers hreaders untyped hun act PT DT lo P l σ)) =
      retypeRef T readers hreaders untyped hun act PT DT lo P
        (selPerm T untyped ((DecoSel.den PT DT σ).take k) * l) (pruneSel PT (DecoSel.drop PT DT k σ))
  | .lit s, k, l, _ => by
      simp only [retypeRef, DecoSel.drop, pruneSel, DecoSel.den]
      rw [LiftedLetters.drop_selWord, untypeSel_drop, selPerm_eq_map T readers untyped hun, untypeSel_take]
  | .ref a m b, k, l, _ => by
      by_cases ha' : a = 0 ∨ (PT).len a = 0
      · have h0 : (PT).len a = 0 := by
          rcases ha' with ha' | ha'
          · rw [ha']
            exact len_typed_zero T lo tl P
          · exact ha'
        simp only [retypeRef, ha', ↓reduceIte, DecoSel.drop]
        rw [pruneSel_refDrop_of_len DT h0]
        rfl
      · have ha : a ≠ 0 := fun h' => ha' (Or.inl h')
        have ha1 := Nat.one_le_iff_ne_zero.mpr ha
        have ea := typedAddr_addrLift (H := H) ha1
        have hc := addrLift_inv_portLiftAt (act := act) lo tl loT P D₀ untyped hcount vals κ hunlo hlo hdual hmate
          ha1 b l
        simp only [retypeRef, ha', ↓reduceIte, DecoSel.drop]
        have e := refDrop_shift lo tl loT hτ P D₀ untyped hcount vals κ hmate hdual
          ((addrLift H a)⁻¹ * portLiftAt T lo P ((a - 1) / Fintype.card H) b l) ((a - 1) / Fintype.card H) m b k
          (addrLift H a)
        rw [mul_inv_cancel_left] at e
        rw [e, ea,
          pruneSel_shiftTerm lo tl P hmate hdual, hc,
          retypeRef_pruneSel_shift lo tl loT P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate _ _ _
            (refOnly_refDrop PT DT a m b k)
            (liftUniform_refDrop_addr T untyped lo tl P DT hmate hdual hlo hunlo a m b k),
          show (selPerm T untyped ((DecoSel.den PT DT (.ref a m b)).take k) * refLift T untyped PT DT a b)⁻¹ *
            (selPerm T untyped ((DecoSel.den PT DT (.ref a m b)).take k) * l) = (refLift T untyped PT DT a b)⁻¹ * l by
              group]
  | .cat x y, k, l, h => by
      have hx : DecoSel.len PT x = (DecoSel.den PT DT x).length := DecoSel.len_eq PT DT x
      simp only [retypeRef, DecoSel.drop, len_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual
        l x h.1]
      split_ifs with hk
      · rw [pruneSel_drop_retypeRef y _ _ h.2, DecoSel.den_cat, List.take_append,
          List.take_of_length_le (l := DecoSel.den PT DT x) (by omega), selPerm_append, mul_assoc, ← hx]
      · simp only [pruneSel, retypeRef]
        rw [pruneSel_drop_retypeRef x k l h.1, pruneSel_retypeRef (hmate := hmate) (hdual := hdual) .., den_pruneSel,
          DecoSel.den_drop, DecoSel.den_cat, List.take_append_of_le_length (by omega), ← mul_assoc, ← selPerm_append,
          List.take_append_drop]
  | .dupRef _ _ _ _, _, _, h => h.elim

/-! ## The cuts of moved terms -/

include hunlo hlo hdual hmate in
/-- **A prefix of a moved term is the moved prefix** in the relifting algebra (the law `take_move` of the walk). -/
theorem liftSelReliftTD_take_move [RT.PrincipalReaders] (k : ℕ) (g : RT.Perms) (l : H) (σ : (ART).Sel) :
    (ART).take k ((ART).move g l σ) = (ART).move g l ((ART).take k σ) := by
  apply Subtype.ext
  change pruneSel PT (DecoSel.take PT DT k (retypeRef T readers hreaders untyped hun act PT DT lo P l
      (moveTyped T readers hreaders untyped hun act PT DT g l σ.1))) =
    retypeRef T readers hreaders untyped hun act PT DT lo P l
      (moveTyped T readers hreaders untyped hun act PT DT g l (pruneSel PT (DecoSel.take PT DT k σ.1)))
  rw [pruneSel_take_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate _ k l
      (noDupRef_moveTyped T readers hreaders untyped hun act PT DT g l σ.1 σ.2),
    pruneSel_take_moveTyped T readers hreaders untyped hun act PT DT hS
      (liftUniform_refTake_addr T untyped lo tl P DT hmate hdual hlo hunlo) g σ.1 k l σ.2]

include hunlo hlo hdual hmate in
/-- **The rest of a moved term after `k` letters is moved at the lift after them** in the relifting algebra (the law
`drop_move` of the walk). -/
theorem liftSelReliftTD_drop_move [RT.PrincipalReaders] (k : ℕ) (g : RT.Perms) (l : H) (σ : (ART).Sel) :
    (ART).drop k ((ART).move g l σ) =
      (ART).move g (wordPerm T.σ ((((ART).den σ).take k).map Sigma.fst) * l) ((ART).drop k σ) := by
  apply Subtype.ext
  change pruneSel PT (DecoSel.drop PT DT k (retypeRef T readers hreaders untyped hun act PT DT lo P l
      (moveTyped T readers hreaders untyped hun act PT DT g l σ.1))) =
    retypeRef T readers hreaders untyped hun act PT DT lo P
      (wordPerm T.σ (((untypeSel readers untyped hun (DecoSel.den PT DT σ.1)).take k).map Sigma.fst) * l)
      (moveTyped T readers hreaders untyped hun act PT DT g
        (wordPerm T.σ (((untypeSel readers untyped hun (DecoSel.den PT DT σ.1)).take k).map Sigma.fst) * l)
        (pruneSel PT (DecoSel.drop PT DT k σ.1)))
  rw [← untypeSel_take, ← selPerm_eq_map T readers untyped hun,
    pruneSel_drop_retypeRef lo tl loT hτ P D₀ untyped hcount vals κ hun hunlo hlo hdual hmate _ k l
      (noDupRef_moveTyped T readers hreaders untyped hun act PT DT g l σ.1 σ.2),
    pruneSel_drop_moveTyped T readers hreaders untyped hun act PT DT hS
      (liftUniform_refDrop_addr T untyped lo tl P DT hmate hdual hlo hunlo) g σ.1 k l σ.2,
    selPerm_take, selPerm_take, letters_den_moveTyped]

end Shift

end SymPlGH.Record.Direct
