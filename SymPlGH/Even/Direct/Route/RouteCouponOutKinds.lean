module

public import SymPlGH.Even.Direct.Route.RouteSelections

/-!
# The letters of the output selected words by kind, read through a map of the letters

Lemmas 14.24, 14.37 and 14.34.

Under a map `un` of the letters along which the numbers of readers factor, the output selected word of a coupon by
the kind of its words (`kindOutSel`) has letters depending on the letters of its input only
(`letters_kindOutSel_eq`), and an input whose letters have the image of the input word gives an output whose letters
have the image of the output word (`map_letters_kindOutSel`). So `kindCouponOut` keeps the images of the letters of
the coupons (`kindCouponOut_map_letters`) and outputs equal letters on inputs of equal letters
(`kindCouponOut_letters_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hpos : ∀ a, 0 < R.readerCount a) {ι : Type}
  (un : Fin R.letters → ι) (hrc : ∀ x y, un x = un y → R.readerCount x = R.readerCount y)

/-- The letters of the output selected word by kind, from the letters of the input. -/
def kindOutLetters : List (Fin R.letters) → List (Fin R.letters) → List (Fin R.letters) → List (Fin R.letters)
  | [a, b], [c, a'], w => if a' = a ∧ R.readerCount c = R.readerCount b then c :: w.take 1 else [c, a']
  | _, v, _ => v

include hrc in
/-- **The letters of the output selected word by kind depend on the letters of the input only**, on an input whose
letters have the image of the input word under a map along which the numbers of readers factor. -/
theorem letters_kindOutSel_eq : ∀ (u v : List (Fin R.letters)) (su : SelWord R), su.letters.map un = u.map un →
    (kindOutSel R hpos u v su).letters = kindOutLetters R u v su.letters
  | [a, b], [c, a'], su, hsu => by
      match su, hsu with
      | [s₀, s₁], hsu =>
          simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
          change SelWord.letters (if a' = a ∧ R.readerCount c = R.readerCount b then swapSel c [s₀, s₁]
            else firstSlotSel R hpos [c, a']) = kindOutLetters R [a, b] [c, a'] (SelWord.letters [s₀, s₁])
          simp only [kindOutLetters]
          by_cases h : a' = a ∧ R.readerCount c = R.readerCount b
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
            have h₁ : s₁.2.val < R.readerCount c := by
              rw [h.2, ← hrc _ _ hsu.2]
              exact s₁.2.isLt
            simp [swapSel, h₁, SelWord.letters]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
            exact letters_firstSlotSel R hpos _
      | [], hsu => simp [SelWord.letters] at hsu
      | [_], hsu => simp [SelWord.letters] at hsu
      | _ :: _ :: _ :: _, hsu => simp [SelWord.letters] at hsu
  | [], v, su, _ => letters_firstSlotSel R hpos v
  | [_], [], su, _ => letters_firstSlotSel R hpos []
  | [x], [c], su, hsu => by
      match su, hsu with
      | [s₀], _ =>
          change SelWord.letters (if h : s₀.2.val < R.readerCount c then [⟨c, ⟨s₀.2.val, h⟩⟩]
            else firstSlotSel R hpos [c]) = [c]
          split_ifs
          · rfl
          · exact letters_firstSlotSel R hpos _
      | [], hsu => simp [SelWord.letters] at hsu
      | _ :: _ :: _, hsu => simp [SelWord.letters] at hsu
  | [_], _ :: _ :: v, su, _ => letters_firstSlotSel R hpos _
  | [_, _], [], su, _ => letters_firstSlotSel R hpos []
  | [_, _], [_], su, _ => letters_firstSlotSel R hpos _
  | [_, _], _ :: _ :: _ :: v, su, _ => letters_firstSlotSel R hpos _
  | _ :: _ :: _ :: u, v, su, _ => letters_firstSlotSel R hpos v

include hrc in
/-- **The output selected word by kind has letters of the image of the output word**, on an input whose letters have
the image of the input word, when a passage `[a, b] → [c, a]` keeps `a`. -/
theorem map_letters_kindOutSel (u v : List (Fin R.letters)) (su : SelWord R) (hsu : su.letters.map un = u.map un) :
    (kindOutSel R hpos u v su).letters.map un = v.map un := by
  rw [letters_kindOutSel_eq R hpos un hrc u v su hsu]
  match u, v, su, hsu with
  | [a, b], [c, a'], [s₀, s₁], hsu =>
      simp only [SelWord.letters, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hsu
      simp only [kindOutLetters]
      by_cases h : a' = a ∧ R.readerCount c = R.readerCount b
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        simp [SelWord.letters, hsu.1, h.1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  | [a, b], [c, a'], [], hsu => simp [SelWord.letters] at hsu
  | [a, b], [c, a'], [_], hsu => simp [SelWord.letters] at hsu
  | [a, b], [c, a'], _ :: _ :: _ :: _, hsu => simp [SelWord.letters] at hsu
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | [_, _], [], _, _ => rfl
  | [_, _], [_], _, _ => rfl
  | [_, _], _ :: _ :: _ :: _, _, _ => rfl
  | _ :: _ :: _ :: _, _, _, _ => rfl

include hrc in
/-- **The coupons output by kind keep the images of their letters** (`hcU` of the facts of the word nodes). -/
theorem kindCouponOut_map_letters (k : Fin R.signature.coupons) (g : R.Perms) (su : SelWord R)
    (hsu : su.letters.map un = (R.signature.input k).map un) :
    (kindCouponOut R hpos k g su).letters.map un = (R.signature.output k).map un :=
  map_letters_kindOutSel R hpos un hrc _ _ su hsu

include hrc in
/-- **The coupons output by kind equal letters on inputs of equal letters** (`hc_l` of the facts of the word nodes). -/
theorem kindCouponOut_letters_eq (k : Fin R.signature.coupons) (g g' : R.Perms) (su su' : SelWord R)
    (h : su.letters = su'.letters) (hsu : su.letters.map un = (R.signature.input k).map un) :
    (kindCouponOut R hpos k g su).letters = (kindCouponOut R hpos k g' su').letters := by
  have hsu' : su'.letters.map un = (R.signature.input k).map un := h ▸ hsu
  change (kindOutSel R hpos _ _ su).letters = (kindOutSel R hpos _ _ su').letters
  rw [letters_kindOutSel_eq R hpos un hrc _ _ su hsu, letters_kindOutSel_eq R hpos un hrc _ _ su' hsu', h]

end Generic

end SymPlGH.Record.Direct
