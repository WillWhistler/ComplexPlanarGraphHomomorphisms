module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalCountBridge

/-!
# Exact source-paid count for a consistent dense cyclic system

The paid Smith trace preserves the number of canonical solutions.
A witness makes the transformed diagonal consistent, so its
scalar-kernel product counts that solution set exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open scoped Classical

/-- The paid diagonal scalar-kernel count equals the number of
original canonical solutions whenever the original system has a
canonical witness. -/
theorem denseZeroSeedTraceDiagonalKernelCountProgram_exact_solutions
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (witness : CanonicalLabelWord (p ^ exponent) system.1)
    (hwitness : DenseSystemSolution (p ^ exponent)
      system witness.val) :
    (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
      (pow_pos hp.pos exponent)).run system =
    Nat.card {word : CanonicalLabelWord
      (p ^ exponent) system.1 //
        DenseSystemSolution (p ^ exponent)
          system word.val} := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  let transformed := denseZeroSeedTraceMatrix p exponent system
  have htransValid : DenseSystemValid (p ^ exponent)
      transformed :=
    denseZeroSeedTraceMatrix_valid
      p exponent hp hexponent system hvalid
  have hprofile : DenseDiagonalProfile transformed :=
    denseZeroSeedTraceMatrix_diagonalProfile
      p exponent hp hexponent system hvalid
  let solutionEquiv := denseZeroSeedTraceSolutionEquiv
    p exponent hp hexponent system hvalid
  let transformedWitness :=
    solutionEquiv.symm ⟨witness, hwitness⟩
  have hwitnessTrans : DenseSystemSolution (p ^ exponent)
      transformed transformedWitness.val.val := by
    simpa [transformed, denseZeroSeedTraceMatrix,
      denseZeroSeedCosetProgram_run,
      solutionEquiv] using transformedWitness.property
  have htail : DenseDiagonalZeroTail transformed :=
    ((denseDiagonal_solution_iff (p ^ exponent)
      transformed htransValid hprofile
      transformedWitness.val.val).mp hwitnessTrans).1
  have hwidth : transformed.1 = system.1 :=
    denseZeroSeedTraceMatrix_width
      p exponent hp hexponent system hvalid
  let wordTrans : CanonicalLabelWord
      (p ^ exponent) transformed.1 :=
    ⟨transformedWitness.val.val, by
      rw [hwidth]
      exact transformedWitness.val.property⟩
  have hcount := diagonalKernelCountProgram_dense_exact_of_solution
    (p ^ exponent) transformed htransValid hprofile htail
      wordTrans (by simpa [wordTrans] using hwitnessTrans)
  have htrace := denseZeroSeedTrace_solution_card_eq
    p exponent hp hexponent system hvalid
  calc
    (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
        (pow_pos hp.pos exponent)).run system =
      (diagonalKernelCountProgram (p ^ exponent)).run
        (List.ofFn (denseNumericDiagonal transformed)) := by
      rw [denseZeroSeedTraceDiagonalKernelCountProgram_run,
        denseZeroSeedTraceDiagonalNumericProgram_run,
        denseDiagonalNumericProgram_run]
      rfl
    _ = Nat.card {word : CanonicalLabelWord
          (p ^ exponent) transformed.1 //
            DenseSystemSolution (p ^ exponent)
              transformed word.val} := hcount
    _ = Nat.card {word : CanonicalLabelWord
          (p ^ exponent) system.1 //
            DenseSystemSolution (p ^ exponent)
              transformed word.val} := by
      conv_rhs => rw [← hwidth]
    _ = Nat.card {word : CanonicalLabelWord
          (p ^ exponent) system.1 //
            DenseSystemSolution (p ^ exponent)
              system word.val} := by
      simpa [transformed, denseZeroSeedTraceMatrix,
        denseZeroSeedCosetProgram_run] using htrace

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
