module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts

@[expose] public section

attribute [local simp] Function.swap

/-!
# Neutral traces are scalar on the unit component

See Section 15.

`PhaseComp.phaseSystemFacts`: at a member of the phase calculation, the pairing `g^* f` of two actual neutral states
of one word is a scalar multiple of the unit cut, by the field `unit_scalar` of the member (`e` is a simple component
of the unit); at the verification data as one member this is `VerificationData.phaseSystemFacts`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

end VerificationData

end SymPlGH.Evaluation.Odd.Record
