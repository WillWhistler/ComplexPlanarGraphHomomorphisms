module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalCountBridge

/-!
# Exact source-paid count of prime-power Gram coefficient solutions

The raw Gram system is homogeneous, so zero is a solution. The paid
Smith trace preserves the number of solutions by a bijective column
replay. Its transformed diagonal is consistent, allowing the same
scalar-kernel product to count the complete affine diagonal fibre.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicGramPreimageCountExact := natBitEncoding
abbrev FiniteNetworkCyclicGramPreimageCountExact.NLL := listBitEncoding (listBitEncoding N_finiteNetworkCyclicGramPreimageCountExact)
open FiniteNetworkCyclicGramPreimageCountExact

/-- Zero is a canonical solution of every verified raw square Gram
system with zero right-hand sides. -/
theorem rawPrimePowerGram_zero_solution
    (p exponent width : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ exponent) width rows) :
    DenseSystemSolution (p ^ exponent)
      (rawPrimePowerGramDenseSystem rows)
      (List.replicate rows.length 0) := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  refine ⟨rawPrimePowerGramDenseSystem_valid
      p exponent width hp hexponent rows hrows,
    by simp [rawPrimePowerGramDenseSystem], ?_, ?_⟩
  · intro value hvalue
    have : value = 0 := by
      simpa using (List.mem_replicate.mp hvalue).2
    subst value
    exact pow_pos hp.pos exponent
  · intro row hrow
    obtain ⟨source, hsource, rfl⟩ :=
      List.mem_map.mp hrow
    simp [denseCyclicRowValue]

/-- The actual paid Smith count from raw Gram rows equals the number
of original canonical coefficient solutions. This includes redundant
columns and arbitrary zero diagonal entries. -/
theorem primePowerGramSmithPreimageCountProgram_exact_solutions
    (p exponent width : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ exponent) width rows) :
    (primePowerGramSmithPreimageCountProgram p exponent
      (pow_pos hp.pos exponent)).run rows =
    Nat.card {word : CanonicalLabelWord
      (p ^ exponent) rows.length //
        DenseSystemSolution (p ^ exponent)
          (rawPrimePowerGramDenseSystem rows) word.val} := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  let system := rawPrimePowerGramDenseSystem rows
  let transformed :=
    denseZeroSeedTraceMatrix p exponent system
  have hvalid : DenseSystemValid (p ^ exponent) system :=
    rawPrimePowerGramDenseSystem_valid
      p exponent width hp hexponent rows hrows
  have htransValid : DenseSystemValid (p ^ exponent)
      transformed :=
    denseZeroSeedTraceMatrix_valid
      p exponent hp hexponent system hvalid
  have hprofile : DenseDiagonalProfile transformed :=
    denseZeroSeedTraceMatrix_diagonalProfile
      p exponent hp hexponent system hvalid
  let zeroWord : CanonicalLabelWord
      (p ^ exponent) system.1 :=
    ⟨List.replicate system.1 0, by
      constructor
      · simp
      · intro value hvalue
        have hzero : value = 0 := by
          simpa using (List.mem_replicate.mp hvalue).2
        subst value
        exact pow_pos hp.pos exponent⟩
  have hzero : DenseSystemSolution (p ^ exponent)
      system zeroWord.val := by
    simpa [system, zeroWord, rawPrimePowerGramDenseSystem]
      using rawPrimePowerGram_zero_solution
        p exponent width hp hexponent rows hrows
  let solutionEquiv := denseZeroSeedTraceSolutionEquiv
    p exponent hp hexponent system hvalid
  let transformedWitness :=
    solutionEquiv.symm ⟨zeroWord, hzero⟩
  have hwitness : DenseSystemSolution (p ^ exponent)
      transformed transformedWitness.val.val := by
    simpa [transformed, denseZeroSeedTraceMatrix,
      denseZeroSeedCosetProgram_run,
      solutionEquiv] using transformedWitness.property
  have htail : DenseDiagonalZeroTail transformed :=
    ((denseDiagonal_solution_iff (p ^ exponent)
      transformed htransValid hprofile
      transformedWitness.val.val).mp hwitness).1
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
      wordTrans (by simpa [wordTrans] using hwitness)
  have htrace := denseZeroSeedTrace_solution_card_eq
    p exponent hp hexponent system hvalid
  calc
    (primePowerGramSmithPreimageCountProgram p exponent
        (pow_pos hp.pos exponent)).run rows =
      (diagonalKernelCountProgram (p ^ exponent)).run
        (List.ofFn (denseNumericDiagonal transformed)) := by
      calc
        (primePowerGramSmithPreimageCountProgram p exponent
            (pow_pos hp.pos exponent)).run rows =
          (denseZeroSeedTraceDiagonalKernelCountProgram
            p exponent (pow_pos hp.pos exponent)).run
              system :=
          primePowerGramSmithPreimageCountProgram_run
            p exponent (pow_pos hp.pos exponent) rows
        _ = (diagonalKernelCountProgram
              (p ^ exponent)).run
            ((denseZeroSeedTraceDiagonalNumericProgram
              p exponent).run system) :=
          denseZeroSeedTraceDiagonalKernelCountProgram_run
            p exponent (pow_pos hp.pos exponent) system
        _ = (diagonalKernelCountProgram
              (p ^ exponent)).run
            (denseDiagonalNumericProgram.run transformed) := by
          rw [denseZeroSeedTraceDiagonalNumericProgram_run]
          rfl
        _ = (diagonalKernelCountProgram
              (p ^ exponent)).run
            (List.ofFn (denseNumericDiagonal transformed)) := by
          rw [denseDiagonalNumericProgram_run]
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
    _ = Nat.card {word : CanonicalLabelWord
          (p ^ exponent) rows.length //
            DenseSystemSolution (p ^ exponent)
              (rawPrimePowerGramDenseSystem rows) word.val} := rfl

/-- The same paid count has the exact typed coefficient-set statement
used by the semantic Gram radical bridge. -/
theorem primePowerGramSmithPreimageCountProgram_exact_typed
    (p exponent width : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (rows : List (List ℕ))
    (hrows : PrimePowerSquareGramWord
      (p ^ exponent) width rows) :
    (primePowerGramSmithPreimageCountProgram p exponent
      (pow_pos hp.pos exponent)).run rows =
    Nat.card
      {coefficients : Fin rows.length → ZMod (p ^ exponent) //
        DenseSystemSolution (p ^ exponent)
          (rawPrimePowerGramDenseSystem rows)
          (List.ofFn fun i => (coefficients i).val)} := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  calc
    (primePowerGramSmithPreimageCountProgram p exponent
        (pow_pos hp.pos exponent)).run rows =
      Nat.card {word : CanonicalLabelWord
        (p ^ exponent) rows.length //
          DenseSystemSolution (p ^ exponent)
            (rawPrimePowerGramDenseSystem rows) word.val} :=
      primePowerGramSmithPreimageCountProgram_exact_solutions
        p exponent width hp hexponent rows hrows
    _ = Nat.card
        {coefficients : Fin rows.length → ZMod (p ^ exponent) //
          DenseSystemSolution (p ^ exponent)
            (rawPrimePowerGramDenseSystem rows)
            (List.ofFn fun i => (coefficients i).val)} :=
      Nat.card_congr (canonicalWordRingSolutionEquiv
        (p ^ exponent) rows.length
        (DenseSystemSolution (p ^ exponent)
          (rawPrimePowerGramDenseSystem rows)))

/-- Attach any source-paid Smith redundancy counter to the concrete
Gram-preimage counter and divide with the checked binary TM2. -/
noncomputable def primePowerGramRadicalCardProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (redundancyCount :
      Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicGramPreimageCountExact) :
    Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicGramPreimageCountExact :=
  radicalCardFromSmithCountsProgram NLL
    (primePowerGramSmithPreimageCountProgram
      p exponent hpositive) redundancyCount

/-- The prime power radical program computes the radical size from the Smith preimage count. -/
@[simp] theorem primePowerGramRadicalCardProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (redundancyCount :
      Program (List (List ℕ)) ℕ NLL N_finiteNetworkCyclicGramPreimageCountExact)
    (rows : List (List ℕ)) :
    (primePowerGramRadicalCardProgram p exponent
      hpositive redundancyCount).run rows =
      (primePowerGramSmithPreimageCountProgram p exponent
        hpositive).run rows /
      redundancyCount.run rows :=
  radicalCardFromSmithCountsProgram_run NLL
    (primePowerGramSmithPreimageCountProgram
      p exponent hpositive) redundancyCount rows

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
