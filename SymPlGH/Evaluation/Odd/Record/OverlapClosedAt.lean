module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.OverlapClosed
public import SymPlGH.Evaluation.Odd.Record.OverlapGuard

/-!
# The overlap program of the record pairs

Lemma 15.24, with Lemma 15.21 and Theorem 15.22 evaluating the overlap of the two products with their scalar
factors: `OverlapProgramAt` from Lemma 15.21 (`Overlap.overlapPartExists`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {V : VerificationData R laws} {P : PhaseRecipe R laws} {E : TreeEncoding P}

/-- **The overlap of the record pairs is a program** (Lemmas 15.21 and 15.24). -/
theorem overlapProgramAt (Rl : P.Realizes V E) : OverlapProgramAt Rl :=
  overlapProgramAt_of_part Overlap.overlapPartExists Rl

end SymPlGH.Evaluation.Odd.Record
