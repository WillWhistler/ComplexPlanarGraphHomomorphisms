module

public import SymPlGH.Evaluation.Odd.Record.Entry
public import SymPlGH.Evaluation.Odd.Record.Compiler

/-!
# Cap systems with prescribed cap coupons

Lemma 15.23 (the outside arcs capped by the genuine dualities), Lemma 15.16. `CapsUse P c`: `c` is a
cap system (`IsCapSystem`) each of whose cap coupons satisfies `P`. With `P` the
caps of the signature (indices from `coupons + letters` on) it says that the caps of a record expression are the
dualities of the letters.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L)

/-- **A cap system whose cap coupons satisfy `P`.** -/
inductive CapsUse (P : Fin R.signature.coupons → Prop) : ∀ {w : List (Fin R.letters)}, Expr R.signature w [] → Prop
  | done : CapsUse P (Expr.id [])
  | cap {l r : List (Fin R.letters)} (k : Fin R.signature.coupons) (hk : R.signature.output k = [])
      (rest : Expr R.signature (l ++ [] ++ r) []) : P k → CapsUse P rest →
        CapsUse P (Expr.comp (Expr.tensor (Expr.tensor (Expr.id l)
          (hk ▸ Expr.coupon k : Expr R.signature (R.signature.input k) [])) (Expr.id r)) rest)

variable {R}

/-- A cap system with prescribed cap coupons is a cap system. -/
theorem CapsUse.is_cap_system {P : Fin R.signature.coupons → Prop} {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (h : R.CapsUse P c) : IsCapSystem c := by
  induction h with
  | done => exact IsCapSystem.done
  | cap k hk rest _ _ ih => exact IsCapSystem.cap k hk rest ih

/-- Weakening the prescription. -/
theorem CapsUse.mono {P Q : Fin R.signature.coupons → Prop} (hPQ : ∀ k, P k → Q k) {w : List (Fin R.letters)}
    {c : Expr R.signature w []} (h : R.CapsUse P c) : R.CapsUse Q c := by
  induction h with
  | done => exact CapsUse.done
  | cap k hk rest hk' _ ih => exact CapsUse.cap k hk rest (hPQ k hk') ih

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
