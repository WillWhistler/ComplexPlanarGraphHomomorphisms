module

public import SymPlGH.Even.Direct.Lifted.LiftedTableTyped
public import SymPlGH.Even.Direct.Table.TableFlowKinds

/-!
# The table rule at the lifts at a table onto summed letters and at a table with no reader

Lemmas 14.34 and 14.37, read at the lifts (Lemma 14.24).

A table off the strips whose target letters are all summed carries its input at a right lift
(`flowAtL_liftTab_summed`) when the turn tuple reads the first slot at every reader of the typed image of its entry and
the typed image is compatible, at every consistent labelling reading the first slots, with the typed selected word of
every input agreeing with the source: the typed image has such a labelling (`exists_labels_of_readLetters`), and the
output agrees off the summed letters with every word of the target letters. An entry with no reader slot, no read block
and no occurrence read at its output has a typed image of the same kind (`readSlots_typedImage`,
`noReadBlocks_typedImage`, `noOccReads_typedImage`), compatible at every labelling and every selection
(`exprCompat_of_noReads`): so a table with such an entry onto summed letters carries its input at the empty turn tuple
(`flowAtL_liftTab_noReads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TableSummed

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
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)
  (hposT : ∀ a, 0 < RT.readerCount a)

include couponLettersL hposT in
/-- **A table onto summed letters carries its input at a right lift** (Lemmas 14.24 and 14.34): off
the strips, at an untwisted entry whose target letters are all summed, when the turn tuple reads the first slot at
every reader of the typed image and the typed image is compatible, at every consistent labelling reading the first
slots, with the typed selected word of every input agreeing with the source. -/
theorem flowAtL_liftTab_summed (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt tt : List (Fin d)) (Aw Bw : SelWord RT)
    (htt : tt.map Fin.val =
      (SymPlGH.Evaluation.Odd.Record.Expr.readLetters (LiftedLetters.typedImage I ρ e hU)).map fun _ => 0)
    (hcomp : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      (∀ x ∈ readVals (LiftedLetters.typedImage I ρ e hU) ℓT, x = 0) →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT
          (T.selWord R₀.readerCount hreaders σ (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ)))
    (hsum : ∀ a ∈ (portWordAt ws t).map X.letterOf, sm a = true) (hBl : Bw.length = (portWordAt ws t).length) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt tt ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  have hz : ∀ ℓT, readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ x ∈ readVals (LiftedLetters.typedImage I ρ e hU) ℓT, x = 0 := by
    intro ℓT hv x hx
    rw [hv, htt] at hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
    rfl
  refine flowAtL_liftTab_of_typed T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm l s t hst he hU ρ yt tt Aw Bw ?_ (fun ℓT hc hv => hcomp ℓT hc (hz ℓT hv))
    fun ℓT _ _ σ hσ => ⟨T.letters_outSelL couponLettersL ρ e _ σ hσ.1, by rw [hBl, List.length_map],
      fun i a hi hs => absurd (hsum a (List.mem_of_getElem? hi)) (by rw [hs]; decide)⟩
  obtain ⟨ℓT, hc, -, hv⟩ := exists_labels_of_readLetters (laws := laws) (LiftedLetters.typedImage I ρ e hU) _
    (letters_zeroSel hposT _)
  exact ⟨ℓT, hc, by rw [hv, vals_zeroSel, htt]⟩

variable {carries₀ : Fin R₀.signature.coupons → Bool} (hcar : ∀ ρ k, carriesT (I.coupon ρ k) = carries₀ k)

include couponLettersL hposT hcar in
/-- **A table with no reader onto summed letters carries its input at a right lift** (Lemmas 14.24, 14.34 and 14.37):
off the strips, at an untwisted entry with no reader slot, no read block and no occurrence read at its output, whose
target letters are all summed, at the empty turn tuple. -/
theorem flowAtL_liftTab_noReads (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt : List (Fin d)) (Aw Bw : SelWord RT)
    (hno : readSlots e = [] ∧ Expr.NoReadBlocks e ∧ Expr.NoOccReads carries₀ e)
    (hsum : ∀ a ∈ (portWordAt ws t).map X.letterOf, sm a = true) (hBl : Bw.length = (portWordAt ws t).length) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt [] ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  have hrs : readSlots (LiftedLetters.typedImage I ρ e hU) = [] := by
    rw [readSlots_typedImage (I := I) ρ e hU]
    exact hno.1
  have hrl : SymPlGH.Evaluation.Odd.Record.Expr.readLetters (LiftedLetters.typedImage I ρ e hU) = [] := by
    have h := length_readLetters (LiftedLetters.typedImage I ρ e hU)
    rw [hrs] at h
    exact List.eq_nil_of_length_eq_zero h
  refine flowAtL_liftTab_summed T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm couponLettersL hposT l s t hst he hU ρ yt [] Aw Bw (by rw [hrl]; rfl)
    (fun ℓT _ _ σ _ => exprCompat_of_noReads _ hrs (noReadBlocks_typedImage (I := I) ρ e hU hno.2.1)
      (noOccReads_typedImage I hcar ρ e hU hno.2.2) ℓT _) hsum hBl

end TableSummed

end SymPlGH.Record.Direct
