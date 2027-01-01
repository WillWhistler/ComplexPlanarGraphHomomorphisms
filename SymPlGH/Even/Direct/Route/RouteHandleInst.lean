module

public import SymPlGH.Even.Direct.Route.RouteHLRep
public import SymPlGH.Even.Direct.Typed.TypedImageSel

/-!
# The output relations of the handles at the coupon outputs of the route

Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 14.24).

At the coupon outputs at the lifts read from the coupon outputs of the typed datum (`couponOutLOf`), the output at
the lifts of every untwisted expression is the output of its typed image on the typed input
(`selWord_outSelL_couponOutLOf`, from `LiftedLetters.outSel_typedImage`). This is the output relation the
representations of the readers (`routeRdH_rep`), of the word nodes (`tdBH_word_rep`) and of the island cores
(`routeIH_rep`) take as a hypothesis.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Inst

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {R₀ : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (readers : Fin R₀.letters → ℕ)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a) (un : Fin RT.letters → Fin R₀.letters)
  (hun : ∀ x, RT.readerCount x = readers (un x)) (hunlo : ∀ l a, un (T.lo l a) = a)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (couponOut : Fin RT.signature.coupons → RT.Perms → SelWord RT → SelWord RT)
  (couponLetters : ∀ k g (su : SelWord RT), su.letters = RT.signature.input k →
    (couponOut k g su).letters = RT.signature.output k)

include hunlo couponLetters in
/-- **At the coupon outputs read from the typed datum, the output at the lifts of an untwisted expression is the
output of its typed image** on the typed input, both read at the left lifts of their words
(`LiftedLetters.outSel_typedImage` with `couponOutLOf_spec`). -/
theorem selWord_outSelL_couponOutLOf (ρ : H) {u v : List (Fin R₀.letters)}
    (e : SymPlGH.Evaluation.Odd.Record.Expr R₀.signature u v)
    (hU : SymPlGH.Evaluation.Odd.Record.Expr.Untwisted T.σ e)
    (ℓ : SymPlGH.Evaluation.Odd.Record.Expr.Labels RT.Perms readers e) (tu : TSel readers) (htu : TSel.letters tu = u) :
    T.selWord readers hreaders
        (T.outSelL readers hreaders (couponOutLOf T readers hreaders un hun I couponOut) ρ e ℓ tu)
        (leftLift T.σ v ρ) =
      outSel couponOut (LiftedLetters.typedImage I ρ e hU) (LiftedLetters.typedLabel I readers hreaders ρ e hU ℓ)
        (T.selWord readers hreaders tu (leftLift T.σ u ρ)) :=
  (T.outSel_typedImage readers hreaders I couponOut (couponOutLOf T readers hreaders un hun I couponOut)
    (fun ρ' k g tu' h' => couponOutLOf_spec T readers hreaders un hun I couponOut hunlo couponLetters ρ' k g tu' h')
    (fun ρ' k g tu' h' => letters_couponOutLOf T readers hreaders un hun I couponOut hunlo couponLetters ρ' k g tu' h')
    ρ e hU ℓ tu htu).symm

end Inst

end SymPlGH.Record.Direct
