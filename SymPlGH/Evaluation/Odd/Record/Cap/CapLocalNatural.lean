module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapLocalRule
public import SymPlGH.Evaluation.Odd.Record.TermAdjointValue
public import SymPlGH.Evaluation.Odd.Record.CapsUse

/-!
# Natural caps

Lemma 15.16 (the caps pass the reference), Lemma 13.27. A cap system whose cap
coupons are natural coupons (`CapsUse`, with `NaturalCoupon`: the completion commutes with left multiplication)
has natural caps in the sense of the local cap rule (`capsNatural_of_capsUse`): the term of a natural coupon is
twisted by `1`, so it vanishes off the label `1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The term of a natural coupon vanishes off the label `1`.** -/
theorem topLabel_eq_one_of_natural (k : Fin R.signature.coupons) (hk : R.NaturalCoupon laws k) :
    ∀ (v : List (Fin R.letters)) (h : R.signature.output k = v)
      (lab : Expr.Labels R.Perms R.readerCount (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v)),
      R.termX laws (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) lab ≠ 0 →
        R.topLabel (h ▸ Expr.coupon k : Expr R.signature (R.signature.input k) v) lab = 1 := by
  intro v h
  subst h
  intro g hg
  rw [termX_coupon, twistPart_of_twisted laws (R.twisted_one hk) g] at hg
  change g = 1
  by_contra hne
  exact hg (by simp [Ne.symm hne])

/-- **A cap system with natural cap coupons has natural caps.** -/
theorem capsNatural_of_capsUse {w : List (Fin R.letters)} {c : Expr R.signature w []}
    (h : R.CapsUse (R.NaturalCoupon laws) c) : R.CapsNatural laws c := by
  induction h with
  | done => trivial
  | @cap l r k hk rest hn _ ih =>
    exact ⟨⟨(R.labels_cast_coupon k [] hk).2, R.topLabel_eq_one_of_natural laws k hn [] hk⟩, ih⟩

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
