module

public import SymPlGH.Even.Direct.Lifted.LiftedTableTyped
public import SymPlGH.Even.Direct.Table.TableFlowKinds

/-!
# The table rule at the lifts at a read gate

Lemma 14.37 (the read gate of a word subdivision), Lemmas 14.34 and 14.37, read at the lifts
(Lemma 14.24).

When the typed image of an entry is a read gate (`readFold`) of a far word, the turn tuple read by a selected word `z`
of its reader letters gives a consistent labelling (`exists_labels_of_readLetters`); on the diagonal, every far letter
and its dual letter reading one slot, the typed image is compatible with every selection (`exprCompat_of_readFold`);
and its output reads the far letters and their duals at the positions of `z`, the inner port between them
(`outSel_of_readFold`). So a table whose entry has such a typed image carries its input at a right lift
(`flowAtL_liftTab_readFold`) when the inner port of its target is summed and the target reads its far letters and
their duals at the positions of `z`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section TableReadFold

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
  (couponLettersT : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOutT k g su).letters = RT.signature.output k)
  (far dualL : Fin RT.letters → Fin RT.letters)
  (nextPort : Fin RT.letters → List (Fin RT.letters) → List (Fin RT.letters))
  (gate : ∀ (a : Fin RT.letters) (Q : List (Fin RT.letters)),
    OExpr RT.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))
  (hgR : ∀ a Q, readSlots (gate a Q) = [])

include hco couponLettersL couponLettersT hgR in
/-- **A table whose entry has a read gate as typed image carries its input at a right lift**
(Lemmas 14.24, 14.34 and 14.37): off the strips, at the turn tuple read by a selected word `z` of the far letters and
their duals in reverse order, on the diagonal, when the target reads its far letters and their duals at the positions of
`z`, its inner port, between them, being summed. -/
theorem flowAtL_liftTab_readFold (l : ℕ) (s t : ℕ × Bool) (hst : isStrip l = false)
    {e : OExpr R₀.signature ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf)}
    (he : X.table l (portWordAt ws s) (portWordAt ws t) = some e) (hU : Expr.Untwisted T.σ e) (ρ : H)
    (yt tt : List (Fin d)) (Aw Bw : SelWord RT) (W Q : List (Fin RT.letters))
    (hsig : (⟨_, _, LiftedLetters.typedImage I ρ e hU⟩ : Σ a b, OExpr RT.signature a b) =
      ⟨_, _, readFold far dualL nextPort gate W Q⟩)
    (z : SelWord RT) (hzl : z.letters = W.map far ++ (W.map dualL).reverse)
    (hzt : z.map (fun x => x.2.val) = tt.map Fin.val)
    (hdiag : TurnDiag W.length (fun k => (tt.map Fin.val).getD k 0))
    (hBl : Bw.length = (portWordAt ws t).length)
    (hmid : ∀ k a, W.length ≤ k → k + W.length < (portWordAt ws t).length →
      ((portWordAt ws t).map X.letterOf)[k]? = some a → sm a = true)
    (hfar : ∀ k a, k < W.length → ((portWordAt ws t).map X.letterOf)[k]? = some a → sm a = false →
      RT.posOf Bw k = RT.posOf z k)
    (hdual : ∀ k a, k < W.length →
      ((portWordAt ws t).map X.letterOf)[(portWordAt ws t).length - W.length + k]? = some a → sm a = false →
      RT.posOf Bw ((portWordAt ws t).length - W.length + k) = RT.posOf z (W.length + k)) :
    FlowAtL T hreaders code act inProgram outP X ws letterCup couponOutL carries
      (T.liftTabC I laws hreaders X ws isStrip couponOutT carriesT) (T.liftTabF I laws hreaders X ws couponOutL) sm ρ
      (.table l s t) yt tt ((portWordAt ws s).map X.letterOf) ((portWordAt ws t).map X.letterOf) Aw Bw := by
  have hrl := readLetters_of_readFold far dualL nextPort gate hgR hsig
  have hlen := length_readSlots_of_readFold far dualL nextPort gate hgR hsig
  have hvT := target_eq_of_readFold far dualL nextPort gate hsig
  have hvl : (portWordAt ws t).length = W.length + ((innerPort nextPort W Q).length + W.length) := by
    have := congrArg List.length hvT
    simpa [LiftedLetters.length_word] using this
  have hzlen : z.length = W.length + W.length := by
    have := congrArg List.length hzl
    simpa [SelWord.letters] using this
  refine flowAtL_liftTab_of_typedOut T I laws hreaders act code X ws isStrip couponOutT carriesT couponOutL letterCup
    carries inProgram outP sm hco couponLettersL l s t hst he hU ρ yt tt Aw Bw ?_ ?_ hBl ?_
  · obtain ⟨ℓT, hc, -, hv⟩ := exists_labels_of_readLetters (laws := laws) (LiftedLetters.typedImage I ρ e hU) z
      (hzl.trans hrl.symm)
    exact ⟨ℓT, hc, hv.trans hzt⟩
  · intro ℓT _ hv σ _
    refine exprCompat_of_readFold far dualL nextPort gate hgR hsig ℓT _ ?_
    rw [hv]
    exact hdiag
  · intro ℓT hc hv σ hσ k a hk hs
    obtain ⟨m, hm, hout⟩ := outSel_of_readFold far dualL nextPort gate hgR hsig couponLettersT ℓT hc _
      (T.letters_selWord R₀.readerCount hreaders σ _ hσ.1) z hzl (hv.trans hzt.symm)
    rw [hout]
    have hkl : k < (portWordAt ws t).length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simpa using this
    have htl : (z.take W.length).length = W.length := by simp [hzlen]
    by_cases h1 : k < W.length
    · rw [posOf_append_left _ _ (by omega), hfar k a h1 hk hs]
      simp [RecordDatum.posOf, h1]
    · by_cases h2 : k + W.length < (portWordAt ws t).length
      · exact absurd (hmid k a (by omega) h2 hk) (by rw [hs]; decide)
      · have hk' : k = (portWordAt ws t).length - W.length + (k - ((portWordAt ws t).length - W.length)) := by
          omega
        have hj : k - ((portWordAt ws t).length - W.length) < W.length := by omega
        rw [hk'] at hk ⊢
        rw [hdual _ a hj hk hs]
        have e1 : (portWordAt ws t).length - W.length + (k - ((portWordAt ws t).length - W.length)) =
            (z.take W.length).length + (m.length + (k - ((portWordAt ws t).length - W.length))) := by
          rw [htl, hm]; omega
        rw [e1, posOf_append_right_of rfl, posOf_append_right_of rfl]
        simp [RecordDatum.posOf, List.getElem?_drop]

end TableReadFold

end SymPlGH.Record.Direct
