module

public import SymPlGH.Even.Direct.Lifted.LiftedTableTyped
public import SymPlGH.Even.Direct.Table.TableFlowCore

/-!
# The table rule at the lifts at a leaf

Lemmas 14.23, 14.34 and 14.37, read at the lifts.

A leaf keeps the letters of its target between one letter before and one after them. When the typed image of its
entry has the origins and links of a leaf (`EntryLinks` at `dlOrig`, `dlSteps`) and is compatible at the consistent
labellings whose four slots of every letter read the position of the letter at the input, a table with such an entry
carries its input at a right lift (`flowAtL_liftTab_leaf`): the turn tuple read by a selected word of the reader letters
of the typed image gives a consistent labelling (`exists_labels_of_readLetters`); when its four slots of the letter `j`
read the position of the letter `j + 1` of the source, the typed image is compatible with the typed selected word of
every input agreeing with the source, its letters off the summed letters, and by the origins of the leaf its output
reads the letter `j` at the first of these slots, the position the target reads there.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TableLeaf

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
  (hco : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    couponOutT (I.coupon ρ k) g (T.selWord R₀.readerCount hreaders tu (leftLift T.σ (R₀.signature.input k) ρ)) =
      T.selWord R₀.readerCount hreaders (couponOutL ρ k g tu) (leftLift T.σ (R₀.signature.output k) ρ))
  (couponLettersL : ∀ ρ k g (tu : TSel R₀.readerCount), TSel.letters tu = R₀.signature.input k →
    TSel.letters (couponOutL ρ k g tu) = R₀.signature.output k)

include hco couponLettersL in
/-- **A table whose entry has a leaf as typed image carries its input at a right lift** (Lemmas 14.34 and 14.37): off
the strips, when the source is the target between one letter before and one after it, the target letters are off the
summed letters, the typed image has the origins and links of a leaf and is compatible where the four slots of every
letter read the position of the letter at the input, the turn tuple is read by a selected word of the reader letters of
the typed image, its four slots of the letter `j` read the position of the letter `j + 1` of the source, and the target
reads at the letter `j` the position of the letter `j + 1` of the source. -/
theorem flowAtL_liftTab_leaf (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt tt : List (Fin d)) (Aw Bw : SelWord RT) (c c' : Fin R₀.letters)
    (hu : (portWordAt ws s).map X.letterOf = c :: ((portWordAt ws t).map X.letterOf ++ [c']))
    (hun : ∀ a ∈ (portWordAt ws t).map X.letterOf, sm a = false)
    (hlinks : EntryLinks laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU)
      (dlOrig (portWordAt ws t).length) (dlSteps (portWordAt ws t).length))
    (hcompat : ∀ ℓT (z : SelWord RT),
      z.letters = T.word ((portWordAt ws s).map X.letterOf) (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ) →
      RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      (∀ j < (portWordAt ws t).length, ∀ i < 4,
        (readVals (LiftedLetters.typedImage I ρ e hU) ℓT).getD (4 * j + i) 0 = RT.posOf z (j + 1)) →
      ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT z)
    (z₀ : SelWord RT) (hzl : z₀.letters = SymPlGH.Evaluation.Odd.Record.Expr.readLetters
      (LiftedLetters.typedImage I ρ e hU))
    (hzt : z₀.map (fun x => x.2.val) = tt.map Fin.val)
    (hval : ∀ j < (portWordAt ws t).length, ∀ i < 4, (tt.map Fin.val).getD (4 * j + i) 0 = RT.posOf Aw (j + 1))
    (hBl : Bw.length = (portWordAt ws t).length)
    (hBm : ∀ j < (portWordAt ws t).length, RT.posOf Bw j = RT.posOf Aw (j + 1)) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt tt ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  -- the input positions of the typed selected word at the letters of the target are those of the source
  have hin : ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
      ∀ j < (portWordAt ws t).length, RT.posOf (T.selWord R₀.readerCount hreaders σ
        (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ)) (j + 1) = RT.posOf Aw (j + 1) := by
    intro σ hσ j hj
    rw [T.posOf_selWord R₀.readerCount hreaders]
    have hj' : j < ((portWordAt ws t).map X.letterOf).length := by simpa using hj
    have hget : ((portWordAt ws s).map X.letterOf)[j + 1]? = some ((portWordAt ws t).map X.letterOf)[j] := by
      rw [hu, List.getElem?_cons_succ, List.getElem?_append_left hj', List.getElem?_eq_getElem hj']
    exact hσ.2.2 (j + 1) _ hget (hun _ (List.getElem_mem hj'))
  have hcomp : ∀ ℓT, RT.ConsistentNode laws (LiftedLetters.typedImage I ρ e hU) ℓT →
      readVals (LiftedLetters.typedImage I ρ e hU) ℓT = tt.map Fin.val →
      ∀ σ : TSel R₀.readerCount, SelAgreeL sm ((portWordAt ws s).map X.letterOf) σ Aw →
        ExprCompat laws couponOutT carriesT (LiftedLetters.typedImage I ρ e hU) ℓT
          (T.selWord R₀.readerCount hreaders σ (leftLift T.σ ((portWordAt ws s).map X.letterOf) ρ)) := by
    intro ℓT hc hv σ hσ
    refine hcompat ℓT _ (T.letters_selWord R₀.readerCount hreaders σ _ hσ.1) hc fun j hj i hi => ?_
    rw [hv, hval j hj i hi, hin σ hσ j hj]
  refine flowAtL_liftTab_of_typedOut T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm hco couponLettersL l s t hst he hU ρ yt tt Aw Bw ?_ hcomp hBl ?_
  · obtain ⟨ℓT, hc, -, hv⟩ := exists_labels_of_readLetters (laws := laws) (LiftedLetters.typedImage I ρ e hU) z₀ hzl
    exact ⟨ℓT, hc, hv.trans hzt⟩
  · intro ℓT hc hv σ hσ k a hk _
    have hkl : k < (portWordAt ws t).length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simpa using this
    have hkT : k < (T.word ((portWordAt ws t).map X.letterOf)
        (leftLift T.σ ((portWordAt ws t).map X.letterOf) ρ)).length := by
      simpa [LiftedLetters.length_word] using hkl
    have hok : (dlOrig (portWordAt ws t).length).getD k .occOut = .turn (4 * k) := by
      simp [dlOrig, List.getD_eq_getElem?_getD, hkl]
    have hL := (hlinks.2.2.2 ℓT _ (T.letters_selWord R₀.readerCount hreaders σ _ hσ.1) hc
      (hcomp ℓT hc hv σ hσ)).1 k hkT (by rw [hok]; exact fun h => by cases h)
    rw [hL, hok, hBm k hkl]
    show (readVals (LiftedLetters.typedImage I ρ e hU) ℓT).getD (4 * k) 0 = _
    have := hval k hkl 0 (by omega)
    rw [Nat.add_zero] at this
    rw [hv, this]

end TableLeaf

end SymPlGH.Record.Direct
