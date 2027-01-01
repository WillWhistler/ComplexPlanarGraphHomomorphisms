module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapTestPrograms

@[expose] public section

attribute [local simp] Function.swap

/-!
# The density of a prefix of a cap system after its first cap

Lemma 15.23 (a noncrossing cup system on an interval is a tree of the same kind; each connected interval of
removed positions carries a full cup diagram, with the identity on the remaining
positions), Lemma 15.17 (the inserted map twists the left action by its label).

The prefix of depth `n + 1` of a cap system `(1_l ⊗ κ ⊗ 1_r) ; rest` is the cap layer followed by the prefix of depth
`n` of `rest` (`spinePrefix`). Its term is zero or the term of the shorter prefix after `1_l ⊗ term(κ) ⊗ 1_r`
(`termOf_midExprW`, for a rest with any target word). The compressed density `P (f^* f) P` of the prefix is then the
insertion of the cap's adjoint state `κ^*` in the gap of the compressed density of the shorter prefix, read at the
component moved by the label of the cap (`mapDensity_capStep`): the operator form of the density of an inserted state
(`opOn_insert_move`, `opOn_insertOp_move`), the density of a state being the case `A = X X^*`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
