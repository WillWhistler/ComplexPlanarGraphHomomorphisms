module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelWitness
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CommuteTests

/-!
# The support witness of a resolution step

See Section 15.

`Resolved.exists_witness`: the records of a resolution step have a support witness
(`Resolved.HypWitness`), from the kernel identity of the cap rule (`Tests.kernelIdentity`) and the
commutation of the tests with the compression (`Tests.commutation`). With it Theorem 15.22 as programs
follows from Step 1 and the terminal case (`overlapProgramsExist_of_steps1`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- **The support witness of the records of a resolution step** (Theorem 15.22). -/
theorem Resolved.exists_witness : Resolved.HypWitness :=
  Resolved.hypWitness_of_commutation Tests.commutation

/-- **(Theorem 15.22) as programs** from Step 1 and the terminal case. -/
theorem overlapProgramsExist_of_steps1 (h1 : Step1Reduction) (ht : TerminalCase) : OverlapProgramsExist :=
  overlapProgramsExist_of_commutation h1 ht Tests.commutation

end SymPlGH.Evaluation.Odd.Overlap
