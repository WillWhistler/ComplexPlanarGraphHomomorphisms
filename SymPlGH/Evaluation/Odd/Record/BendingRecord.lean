module

public import SymPlGH.Evaluation.Odd.Record.BendingTokens
public import SymPlGH.Evaluation.Odd.Record.BendingValue
public import SymPlGH.Evaluation.Odd.Record.BendingDatumMatrices

/-!
# The bent record of the odd record datum

Lemma 15.18 (the record and its sum), Lemma 15.23
(the bent shape).

For a datum with an involutive dual satisfying the snake identities, the bent record of a shaped
expression sums over its labels to the value of the expression (`bentRecord_sum`), and every shaped
expression is the expression of a tree state as data followed by its cap system
(`recordShape_bent`), so its bent record is defined and has the flat shape.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (hdual : ∀ a, R.dual (R.dual a) = a)

/-- **The bent record sums to the value of the expression** (Section 15). -/
theorem bentRecord_sum (laws : R.Laws) (hS : R.Snake) {w : List (Fin R.letters)}
    (y : TreeSyn R.signature w) (c : Expr R.signature w []) :
    ∑ ℓ, (R.bendDatum hdual).recordOf (R.bendDatum_laws hdual laws)
        (bentRecord (R.bendSignature hdual) y c) ℓ =
      Expr.value R.letterDim R.signatureMat (Expr.comp y.toExpr c) () () := by
  rw [recordOf_sum]
  exact congrFun (congrFun (bendValue (B := R.bendSignature hdual)
    (R.bendMatricesStatement hdual hS) y c) ()) ()

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
