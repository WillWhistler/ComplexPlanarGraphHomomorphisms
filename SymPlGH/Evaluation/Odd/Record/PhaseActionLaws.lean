module

public import SymPlGH.Evaluation.Odd.Record.PhaseAction
public import SymPlGH.Evaluation.Odd.Record.WordOpCoords

/-!
# The action laws at a member of the phase calculation

See Section 15.

`PhaseComp.ActionLaws C`: at a member `C`, the product law (the product of the neutral algebra of a word acts by
composition), the adjoint law (the state with the conjugate-transposed fibre operator acts by the adjoint), the action
of an actual state is fixed by the readers of the word on its input, and, on a word whose readers the member does not
cut to zero, faithfulness: the action is faithful on the actual states, and the trace of the action of a state is its
counit.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {S : VerShared R laws} {A : PhaseAction S} (C : PhaseComp A)

/-- **The action laws at a member** (Lemmas 15.17 and 15.24): the product law: the product of the neutral algebra acts
by composition (`act_wordProd`); the adjoint law: the state with the conjugate-transposed fibre operator acts by the
adjoint (`act_adj`); the action of an actual state is fixed by the readers of the word on its input; on a word whose
readers the member does not cut to zero, faithfulness: a state acting as zero is zero (`act_faithful`), and the trace
of the action of a state is its counit `tr(u^* x)`. -/
structure ActionLaws : Prop where
  act_wordProd : ∀ U (p q : C.NMor [] U), A.act U (wordProd p q).1 = ocomp laws (A.act U p.1) (A.act U q.1)
  act_adj : ∀ U (p q : C.NMor [] U) (X : Matrix (WordIdx S.spin U) (WordIdx S.spin U) ℂ),
    p.ω = VerificationData.opCoordsOf S.parity U X →
      q.ω = VerificationData.opCoordsOf S.parity U X.conjTranspose → A.act U q.1 = oadj laws (A.act U p.1)
  act_readerWord : ∀ U (p : C.NMor [] U), ocomp laws (A.act U p.1) (readerWord laws S.reader U) = A.act U p.1
  act_faithful : ∀ U (p : C.NMor [] U), ocut R C.comp (readerWord laws S.reader U) ≠ 0 → A.act U p.1 = 0 → p.1 = 0
  act_trace : ∀ U (p : C.NMor [] U), ocut R C.comp (readerWord laws S.reader U) ≠ 0 →
    Matrix.trace (atUnit (R.regAlgebra laws) (A.act U p.1)) =
      Matrix.trace (atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (A.unitState U)) p.1))

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
