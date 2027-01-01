module

public import SymPlGH.Evaluation.Odd.Record.InsertStepFacts
public import SymPlGH.Evaluation.Odd.Record.JuxtaposeStep
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot line of an inserted state

See Section 15.

A state `X` twisted by `α_g`, inserted after the legs `Wl` of a state by the tensor rule, carries those legs
through its slot line: their pieces move by `g` and the component moves by `α_g`. On the fibre the slot line is
the identity (`W = 1`); on the physical side it is an intertwining relation through the insertion `1 ⊗ X ⊗ 1`,
the unit of the letter algebras of `Um` standing in the gap (`insertUnitState`). `StateTwistLaw`: the slot line
carries the actual states before it; `GapJuxtLaw`: a state put in the gap of another, the second read at the
transported support; `CompressedAt`: an endomorphism compressed to the selected pieces at a component.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace VerificationData

variable (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
