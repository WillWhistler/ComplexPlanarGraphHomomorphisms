module

public import SymPlGH.Paper.Section14PlusCrossDualWord

/-! # The bent law and reference naturality at a two-letter coupon -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

theorem plainBent_coupon_pair (conj : L.K →+* L.K) {u v : List (Fin R.letters)}
    {E : OExpr R.signature u v} {a b d : Fin R.letters} (k : Fin R.signature.coupons)
    (hin : R.signature.input k = [a,b]) (hout : R.signature.output k = [d,a])
    (hsig : (⟨_, _, E⟩ : Σ u v, OExpr R.signature u v) =
      ⟨_, _, castTarget hout (castSource hin (Expr.coupon k))⟩)
    (B : Matrix (WordIdx R.letterDim [d,a]) (WordIdx R.letterDim [a,b]) L.K)
    (hB : HEq (R.signatureMat k) B) (hpass : PassesReference (R := R) [a,b] [d,a] B)
    (hb : ∀ (o o₂ : Fin (R.letterDim b)) (y y₂ : Fin (R.letterDim a)),
      ∑ m : Fin (R.letterDim d), ∑ x : Fin (R.letterDim a),
        B (m,(y,())) (x,(o,())) * conj (B (m,(y₂,())) (x,(o₂,()))) =
        if o = o₂ ∧ y = y₂ then 1 else 0) :
    Expr.PlainPass R E ∧ BentShape R.letterDim conj R.signatureMat E := by
  refine transfer_sigma (fun _ _ e => Expr.PlainPass R e ∧ BentShape R.letterDim conj R.signatureMat e)
    hsig.symm ⟨plainPass_castCoupon k hin hout B hB.symm hpass, ?_⟩
  refine (bentShape_iff R.letterDim conj R.signatureMat (Y := [a]) (c := d) (c₁ := b) _).mpr ?_
  have he := eq_of_heq ((value_castCoupon_heq R.letterDim R.signatureMat k hout hin).trans hB)
  rw [he]
  exact bentLawW_one R.letterDim conj B hb

end SymPlGH.Paper.StepsDiscs
