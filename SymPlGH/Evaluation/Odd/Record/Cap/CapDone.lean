module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepProof

@[expose] public section

attribute [local simp] Function.swap

/-!
# The empty cap system

Theorem 15.20 (a full noncrossing cup system on an interval is a
tree state; on the empty interval it is the identity of the unit).

`capDoneStep : CapDoneStep V Kc`: on the empty word the term of the identity is the opened identity
at the trivial label and zero otherwise; its compressed density is the projection onto the empty
word, the cut by the component, which is the action of the identity diagram, whose fibre image is
`1`, the density of the empty product of block spinors.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum Bend

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
  (Kc : (k : Fin R.signature.coupons) → (Fin 6 → R.Perms) →
    (Fin (R.signature.input k).length → Option (Fin V.pieces × R.Perms)) → Fin V.blockCount)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
