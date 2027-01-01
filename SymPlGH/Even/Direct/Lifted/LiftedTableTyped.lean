module

public import SymPlGH.Even.Direct.Lifted.LiftedTableLift

/-!
# The table rule at the lifts from the typed image of the entry

Lemma 14.34, read at the lifts (Lemma 14.24).

Off the strips, an untwisted entry of a table read at a right lift is read through its typed image: the labels at the
lift read from a turn tuple are the labels whose typed labels the typed image reads from it (`liftSlotLabels_of_typed`).
So a table carries its input at a right lift (`flowAtL_liftTab_of_typed`) when its typed image has a consistent
labelling reading the turn tuple, and at every such labelling it is compatible with the typed selected word of every
input agreeing with the source, and the output selected word of the entry at the lift agrees with the target. When the
typed coupons output the typed selected words of the coupon outputs at the lifts, the output is read on the typed image
(`flowAtL_liftTab_of_typedOut`): the typed selected word of the output at the lift is the output of the typed image on
the typed selected word of the input (`outSel_typedImage`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TableTyped

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)
  (act : H → RT.Perms → RT.Perms) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (X : CompressedExpansion R₀.signature) (ws : WordProgram) (isStrip : ℕ → Bool)
  (couponOutT : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (carriesT : Fin RT.signature.coupons → Bool)
  (couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount)
  (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
  (carries : Fin R₀.signature.coupons → Bool) (inProgram outP : CExpr R₀.signature → H) (sm : Fin R₀.letters → Bool)

/-- **The labels at a lift read from a tuple are read on the typed image**: when the typed image has a consistent
labelling reading the tuple, the labels at the lift read from it are the labels of the labelling chosen there. -/
theorem liftSlotLabels_of_typed (ρ : H) {u v : List (Fin R₀.letters)} (e : OExpr R₀.signature u v)
    (hU : Expr.Untwisted T.σ e) (τ : List (Fin d))
    (hlab : ∃ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT ∧
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = τ.map Fin.val) :
    ∃ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT ∧
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = τ.map Fin.val ∧
      T.liftSlotLabels I laws hreaders ρ e hU τ =
        some ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) := by
  obtain ⟨ℓT, hsl⟩ := slotLabels_isSome (laws := laws) hlab
  obtain ⟨hc, hv⟩ := slotLabels_spec (laws := laws) hsl
  refine ⟨ℓT, hc, hv, ?_⟩
  unfold LiftedLetters.liftSlotLabels
  rw [hsl]
  rfl

/-- **A table carries its input at a right lift through the typed image of its entry** (Lemmas 14.24 and 14.34): off the
strips, at an untwisted entry whose typed image has a consistent labelling reading the turn tuple, when at every such
labelling the typed image is compatible with the typed selected word of every input agreeing with the source and the
output selected word of the entry at the lift agrees with the target. -/
theorem flowAtL_liftTab_of_typed (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt tt : List (Fin d)) (Aw Bw : SelWord RT)
    (hlab : ∃ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT ∧
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val)
    (hC : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT
          (T.selWord R₀.readerCount hreaders σ (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ)))
    (hB : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        SelAgreeL sm ((portWordAt ws t).map X.letterOf)
          (T.outSelL R₀.readerCount hreaders couponOutL ρ e
            ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ) Bw) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt tt ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  obtain ⟨ℓT, hc, hv, hL⟩ := liftSlotLabels_of_typed T I laws hreaders ρ e hU tt hlab
  intro σ hσ
  refine ⟨?_, ?_⟩
  · show T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT l s t ρ tt σ
    unfold LiftedLetters.liftTabC LiftedLetters.liftEntryC
    simp only [hst, Bool.false_eq_true, ↓reduceIte, he, hU, ↓reduceDIte, hL]
    have e₁ : LiftedLetters.typedLabel I R₀.readerCount hreaders ρ e hU
        ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) = ℓT :=
      Equiv.apply_symm_apply _ ℓT
    rw [e₁]
    exact hC ℓT hc hv σ hσ
  · show SelAgreeL sm _ (T.liftTabF I laws hreaders X ws couponOutL l s t ρ tt σ) Bw
    unfold LiftedLetters.liftTabF LiftedLetters.liftEntryF
    simp only [he, hU, ↓reduceDIte, hL]
    exact hB ℓT hc hv σ hσ

variable (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)

include hco couponLettersL in
/-- **A table carries its input at a right lift through the typed image of its entry, its output read on the typed
image** (Lemmas 14.24 and 14.34): as `flowAtL_liftTab_of_typed`, the output agreeing with the
target when the output of the typed image on the typed selected word of the input agrees, position by position off the
summed letters, with the target. -/
theorem flowAtL_liftTab_of_typedOut (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt tt : List (Fin d)) (Aw Bw : SelWord RT)
    (hlab : ∃ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT ∧
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val)
    (hC : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT
          (T.selWord R₀.readerCount hreaders σ (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ)))
    (hBl : Bw.length = (portWordAt ws t).length)
    (hB : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        ∀ i a, ((portWordAt ws t).map X.letterOf)[i]? = some a → sm a = false →
          RT.posOf (outSel couponOutT (LiftedLetters.typedImage I ρ e hU) ℓT
            (T.selWord R₀.readerCount hreaders σ (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ))) i =
            RT.posOf Bw i) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt tt ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  refine flowAtL_liftTab_of_typed T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm l s t hst he hU ρ yt tt Aw Bw hlab hC fun ℓT hc hv σ hσ => ?_
  have hout := T.outSel_typedImage R₀.readerCount hreaders I couponOutT couponOutL hco couponLettersL ρ e hU
    ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) σ hσ.1
  have e₁ : LiftedLetters.typedLabel I R₀.readerCount hreaders ρ e hU
      ((LiftedLetters.typedLabels (G := RT.Perms) I R₀.readerCount hreaders ρ e hU).symm ℓT) = ℓT :=
    Equiv.apply_symm_apply _ ℓT
  rw [e₁] at hout
  refine ⟨T.letters_outSelL couponLettersL ρ e _ σ hσ.1, by rw [hBl, List.length_map], fun i a hi hs => ?_⟩
  have := hB ℓT hc hv σ hσ i a hi hs
  rw [hout, T.posOf_selWord R₀.readerCount hreaders] at this
  exact this

end TableTyped

end SymPlGH.Record.Direct
