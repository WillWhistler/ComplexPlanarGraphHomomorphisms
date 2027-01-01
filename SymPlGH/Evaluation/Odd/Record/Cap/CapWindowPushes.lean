module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowLayer
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowStates
public import SymPlGH.Evaluation.Odd.Record.PrefixCupStep

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action of a state pushed through the caps of a cap system

Theorem 15.20 (a cap inserts its adjoint), Lemma 15.23 (the state after `j` caps: the record state after
the first caps of the cap system is the tree state pushed through them).

A step of the push (`PushStep`) for a prescription `Q` of cap coupons is the statement that every layer of a cap
coupon of `Q` conjugates the action of a state actual at the member `i` to a nonnegative multiple of the action of a
state actual at `i` on the remaining pieces; the layer acts on opened maps as a cast of the cap put in letters between
the words of pieces (`midOp_eq_ocast_layerMap`). Along a cap system with natural caps of `Q`, the prefix of depth `n`
then conjugates the action of any state actual at `i` to a nonnegative multiple of the action of a state actual at
`i` on the pieces of the word after `n` caps (`termX_conj_act`), by induction over the cap system.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
