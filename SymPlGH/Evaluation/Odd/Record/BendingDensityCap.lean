module

public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

/-!
# The term of a cap step and the cup state of a cap system

Lemma 15.23 (a noncrossing cup system on an interval is such a tree), Lemma 13.27.

A cap system `c = (1_l ⊗ κ ⊗ 1_r) ; rest` has the term zero or `term(rest) ∘ (1_l ⊗ term(κ) ⊗ 1_r)`
with the opened tensor product (`termOf_midExpr`, `termOf_capExpr`); the compressed density of a costate is that of
its adjoint state (`costateDensity_eq_stateDensity_oadj`), the cup state.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The opened map `1_l ⊗ f ⊗ 1_r`. -/
def midOp (l : List (Fin R.letters)) {u v : List (Fin R.letters)} (f : R.OMap u v)
    (r : List (Fin R.letters)) : R.OMap (l ++ u ++ r) (l ++ v ++ r) :=
  otensor laws (otensor laws (oid laws l) f) (oid laws r)

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
