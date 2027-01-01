module

public import SymPlGH.Even.Direct.Route.RouteTypedImage

/-!
# Reader layers and expressions with their words

Lemma 14.37 (the readers of the walk), Lemmas 14.34 and 14.37 (the selected parts kept off the summed letters, the
forced tables of the island cores), at the lifts of the letters (Lemma 13.25).

A layer of readers has no coupon, so it is untwisted (`untwisted_readsOn`). Being forced up to the read layers
(`forcedR_of_sigma`) and keeping the selected parts off the summed letters (`keepsSelS_of_sigma`) pass along an
equality of expressions with their words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Reader layers are untwisted -/

section Untwisted

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (σ : Fin n → H)

/-- **A layer of readers is untwisted**: it has no coupon. -/
theorem untwisted_readsOn : ∀ ls : List (Fin n),
    SymPlGH.Evaluation.Odd.Record.Expr.Untwisted σ (readsOn (S := S) ls)
  | [] => trivial
  | _ :: w => ⟨trivial, untwisted_readsOn w⟩

end Untwisted

/-! ## Expressions with their words -/

section Forced

/-- Forced up to read layers along an equality of expressions with their words. -/
theorem forcedR_of_sigma {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
    {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v} {e' : OExpr R.signature u' v'}
    (h : (⟨u, v, e⟩ : Σ a b, OExpr R.signature a b) = ⟨u', v', e'⟩) (hF : ForcedR R laws e) :
    ForcedR R laws e' := by
  cases h
  exact hF

end Forced

section Keeps

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {sm : Fin R.letters → Bool}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- Keeping the selected parts off the summed letters passes along an equality of expressions with their words. -/
theorem keepsSelS_of_sigma {u v u' v' : List (Fin R.letters)} {e : OExpr R.signature u v}
    {e' : OExpr R.signature u' v'} (h : (⟨u, v, e⟩ : Σ a b, OExpr R.signature a b) = ⟨u', v', e'⟩)
    (hk : KeepsSelS laws sm couponOut e') : KeepsSelS laws sm couponOut e := by
  cases h
  exact hk

end Keeps

end SymPlGH.Record.Direct
