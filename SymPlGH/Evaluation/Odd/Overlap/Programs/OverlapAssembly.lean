module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedStep
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestProgram

/-!
# Theorem 15.22 as programs, from its steps

See Theorem 15.22.

`overlapProgramsExist_of_steps`: parts (a) and (b) of Theorem 15.22 as programs follow from Step 1, the
terminal case and the inputs of Steps 2–3 (`Resolved.resolvedStep_of`), part (b) by the zero-test
doubling (`overlapProgramsExist_of_part`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Resolved

/-- **(Theorem 15.22) from its steps.** -/
theorem overlapProgramsExist_of_steps (h1 : Step1Reduction) (ht : TerminalCase) (hmaxl : HypMaximal)
    (htr : HypTransfer) (hmap : HypResMap) (htrace : HypTrace) (hcond : HypCond) (hmem : HypMember)
    (hwit : HypWitness) : OverlapProgramsExist :=
  overlapProgramsExist_of_part
    (overlapPartExists_of_steps h1 (resolvedStep_of hmaxl htr hmap htrace hcond hmem hwit) ht)

end SymPlGH.Evaluation.Odd.Overlap
