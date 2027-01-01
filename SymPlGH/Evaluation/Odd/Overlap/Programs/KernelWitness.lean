module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KernelIdentity
public import SymPlGH.Evaluation.Odd.Overlap.Programs.WitnessAssembly

/-!
# The support witness from the commutation of the tests with the compression

See Section 15.

With the kernel identity of the cap rule (`Tests.kernelIdentity`), the support witness of a resolution
step needs only the commutation of the tests with the compression (`Tests.CommutationStatement`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

/-- **The support witness of a resolution step** from the commutation of the tests with the
compression. -/
theorem Resolved.hypWitness_of_commutation (hC : Tests.CommutationStatement) : Resolved.HypWitness :=
  Resolved.hypWitness_of Tests.kernelIdentity hC

/-- **(Theorem 15.22) as programs** from Step 1, the terminal case and the commutation of the tests with the
compression. -/
theorem overlapProgramsExist_of_commutation (h1 : Step1Reduction) (ht : TerminalCase)
    (hC : Tests.CommutationStatement) : OverlapProgramsExist :=
  overlapProgramsExist_of_kernel h1 ht Tests.kernelIdentity hC

end SymPlGH.Evaluation.Odd.Overlap
