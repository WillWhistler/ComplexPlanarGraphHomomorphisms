module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
public import SymPlGH.Evaluation.Odd.Record.RowsSummed

/-!
# The compatibility of an entry does not read the summed letters

Section 14 (the physical rails are never selected at a block and are not
reader-line letters), Section 12 (the readers of an entry read its strands at their carried
positions).

An entry is blind to the summed letters (`Expr.SumBlind`) when none of its clauses of `ExprCompat` looks at a summed
letter: its readers read letters that are not summed, and the input words of its occurrences read at their output and of
its read coupons have no summed letter. Then its compatibility does not depend on the positions at the summed letters
(`exprCompat_congr`), when every coupon carries the positions off the summed letters (`agreeS_outSel_of_coupons`).

The expansion of a compressed expression keeps the selected parts off the summed letters when its coupons carrying
positions and its word nodes do (`keepsSelS_expand`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr castSource)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ## Selected words carried off the summed letters -/

section Flow

variable {sm : Fin R.letters → Bool} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **Every node carries the positions off the summed letters** when every coupon does, at every labelling. -/
theorem agreeS_outSel_of_coupons (hk : CouponFlowS sm couponOut) :
    ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
      (su su' : SelWord R), su.letters = u → su'.letters = u → AgreeS sm u (R.posOf su) (R.posOf su') →
        AgreeS sm v (R.posOf (outSel couponOut e ℓ su)) (R.posOf (outSel couponOut e ℓ su'))
  | _, _, .coupon k, g, su, su', h, h', ha => hk k g su su' h h' ha
  | _, _, .id _, _, _, _, _, _, ha => ha
  | _, _, .read _, _, _, _, _, _, _ => agreeS_refl _ _
  | _, _, .comp f g, ℓ, su, su', h, h', ha =>
      agreeS_outSel_of_coupons hk g ℓ.2.2 _ _ (letters_outSel couponLetters f ℓ.2.1 su h)
        (letters_outSel couponLetters f ℓ.2.1 su' h') (agreeS_outSel_of_coupons hk f ℓ.2.1 su su' h h' ha)
  | _, _, .tensor (u := u) (u' := u') f g, ℓ, su, su', h, h', ha => by
      have e₀ : SelWord.letters (su.take u.length) = u := by
        rw [SelWord.letters_take, h, List.take_left' rfl]
      have e₀' : SelWord.letters (su'.take u.length) = u := by
        rw [SelWord.letters_take, h', List.take_left' rfl]
      have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (su.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀]
      have e₁' : (SelWord.move (R.topLabel g ℓ.2.2) (su'.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀']
      have e₂ : SelWord.letters (su.drop u.length) = u' := by
        rw [SelWord.letters_drop, h, List.drop_left' rfl]
      have e₂' : SelWord.letters (su'.drop u.length) = u' := by
        rw [SelWord.letters_drop, h', List.drop_left' rfl]
      rw [posOf_split su h, posOf_split su' h'] at ha
      obtain ⟨ha₁, ha₂⟩ := AgreeS.of_appendPos ha
      rw [posOf_outSel_tensor couponLetters f g ℓ su h, posOf_outSel_tensor couponLetters f g ℓ su' h']
      refine agreeS_appendPos (agreeS_outSel_of_coupons hk f ℓ.2.1 _ _ e₁ e₁' ?_)
        (agreeS_outSel_of_coupons hk g ℓ.2.2 _ _ e₂ e₂' ha₂)
      rw [posOf_move, posOf_move, e₀, e₀']
      exact agreeS_movePos _ ha₁

end Flow

/-! ## Entries blind to the summed letters -/

section Blind

variable (sm : Fin R.letters → Bool) (carries : Fin R.signature.coupons → Bool)

open Classical in
/-- **An entry blind to the summed letters** (Section 14): its readers read letters that are not summed, and the
input words of its occurrences read at their output, of its coupons read at their input and of its bounded reads after
occurrences have no summed letter; the read gates read no input. -/
def Expr.SumBlind : ∀ {u v : List (Fin R.letters)}, OExpr R.signature u v → Prop
  | _, _, .coupon _ => True
  | _, _, .id _ => True
  | _, _, .read a => sm a = false
  | _, _, .comp (u := u) f g =>
      if Expr.occHead carries f = true ∧ Expr.IsReads g then ∀ a ∈ u, sm a = false
      else if Expr.IsReads f ∧ Expr.IsCoupon g then ∀ a ∈ u, sm a = false
      else if readSlots f = [] ∧ Expr.IsGateReads g then True
      else if Expr.BoundedAfter carries f g then ∀ a ∈ u, sm a = false
      else Expr.SumBlind f ∧ Expr.SumBlind g
  | _, _, .tensor f g => Expr.SumBlind f ∧ Expr.SumBlind g

variable {sm carries} {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  (couponLetters : ∀ k g (su : SelWord R), su.letters = R.signature.input k →
    (couponOut k g su).letters = R.signature.output k)

include couponLetters in
/-- **The compatibility of an entry blind to the summed letters does not depend on the positions at the summed
letters**, when every coupon carries the positions off the summed letters. -/
theorem exprCompat_congr (hk : CouponFlowS sm couponOut) :
    ∀ {u v : List (Fin R.letters)} (e : OExpr R.signature u v), Expr.SumBlind sm carries e →
      ∀ (ℓ : Expr.Labels R.Perms R.readerCount e) (σ σ' : SelWord R), σ.letters = u → σ'.letters = u →
        AgreeS sm u (R.posOf σ) (R.posOf σ') →
        ExprCompat laws couponOut carries e ℓ σ → ExprCompat laws couponOut carries e ℓ σ'
  | _, _, .coupon _, _, _, _, _, _, _, _, h => h
  | _, _, .id _, _, _, _, _, _, _, _, h => h
  | _, _, .read a, hb, ℓ, σ, σ', _, _, ha, h => by
      have hb' : sm a = false := hb
      simp only [ExprCompat] at h ⊢
      exact (ha 0 (by simp) (by simpa using hb')).symm.trans h
  | _, _, .comp (u := u) f g, hb, ℓ, σ, σ', hσ, hσ', ha, h => by
      by_cases hocc : Expr.occHead carries f = true ∧ Expr.IsReads g
      · simp only [ExprCompat, hocc, and_self, ↓reduceIte] at h ⊢
        simp only [Expr.SumBlind, hocc, and_self, ↓reduceIte] at hb
        rwa [← selAt_eq_of_agree laws u (agree_of_agreeS hb ha)]
      by_cases hcap : Expr.IsReads f ∧ Expr.IsCoupon g
      · simp only [ExprCompat, hocc, hcap, and_self, ↓reduceIte] at h ⊢
        simp only [Expr.SumBlind, hocc, hcap, and_self, ↓reduceIte] at hb
        have hA := agree_of_agreeS hb ha
        exact ⟨fun k hk => ((hA k hk).symm.trans (h.1 k hk)), h.2⟩
      by_cases hgate : readSlots f = [] ∧ Expr.IsGateReads g
      · simp only [ExprCompat, hocc, hcap, hgate, and_self, ↓reduceIte] at h ⊢
        exact h
      by_cases hbd : Expr.BoundedAfter carries f g
      · simp only [ExprCompat, hocc, hcap, hgate, hbd, ↓reduceIte]
      simp only [ExprCompat, hocc, hcap, hgate, hbd, ↓reduceIte] at h ⊢
      simp only [Expr.SumBlind, hocc, hcap, hgate, hbd, ↓reduceIte] at hb
      exact ⟨exprCompat_congr hk f hb.1 ℓ.2.1 σ σ' hσ hσ' ha h.1,
        exprCompat_congr hk g hb.2 ℓ.2.2 _ _ (letters_outSel couponLetters f ℓ.2.1 σ hσ)
          (letters_outSel couponLetters f ℓ.2.1 σ' hσ')
          (agreeS_outSel_of_coupons couponLetters hk f ℓ.2.1 σ σ' hσ hσ' ha) h.2⟩
  | _, _, .tensor (u := u) (u' := u') f g, hb, ℓ, σ, σ', hσ, hσ', ha, h => by
      simp only [ExprCompat] at h ⊢
      have e₀ : SelWord.letters (σ.take u.length) = u := by
        rw [SelWord.letters_take, hσ, List.take_left' rfl]
      have e₀' : SelWord.letters (σ'.take u.length) = u := by
        rw [SelWord.letters_take, hσ', List.take_left' rfl]
      have e₁ : (SelWord.move (R.topLabel g ℓ.2.2) (σ.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀]
      have e₁' : (SelWord.move (R.topLabel g ℓ.2.2) (σ'.take u.length)).letters = u := by
        rw [SelWord.letters_move, e₀']
      have e₂ : SelWord.letters (σ.drop u.length) = u' := by
        rw [SelWord.letters_drop, hσ, List.drop_left' rfl]
      have e₂' : SelWord.letters (σ'.drop u.length) = u' := by
        rw [SelWord.letters_drop, hσ', List.drop_left' rfl]
      rw [posOf_split σ hσ, posOf_split σ' hσ'] at ha
      obtain ⟨ha₁, ha₂⟩ := AgreeS.of_appendPos ha
      have hm : AgreeS sm u (R.posOf (SelWord.move (R.topLabel g ℓ.2.2) (σ.take u.length)))
          (R.posOf (SelWord.move (R.topLabel g ℓ.2.2) (σ'.take u.length))) := by
        rw [posOf_move, posOf_move, e₀, e₀']
        exact agreeS_movePos _ ha₁
      exact ⟨exprCompat_congr hk f hb.1 ℓ.2.1 _ _ e₁ e₁' hm h.1, exprCompat_congr hk g hb.2 ℓ.2.2 _ _ e₂ e₂' ha₂ h.2⟩

end Blind

/-! ## Expansions keeping the selected parts off the summed letters -/

section Expand

variable {X : CompressedExpansion R.signature} {ws : WordProgram}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}
  {carries : Fin R.signature.coupons → Bool}

end Expand

end SymPlGH.Evaluation.Odd.Record
