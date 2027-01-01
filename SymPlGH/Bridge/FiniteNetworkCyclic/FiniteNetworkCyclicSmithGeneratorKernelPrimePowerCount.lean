module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithGeneratorKernelDenseProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithHomogeneousCountExact

/-!
# Source-paid generator relation count at a fixed prime power

The transposed printed generator matrix is homogeneous and therefore
consistent. The paid Smith count is exactly the redundancy of the
original printed generator list.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

abbrev N_finiteNetworkCyclicSmithGeneratorKernelPrimePowerCount := natBitEncoding

/-- The coefficient-zero word solves the transposed homogeneous
generator system. -/
theorem cosetGeneratorKernelDenseSystem_zero_solution
    (modulus : ℕ) (coset : CosetWord)
    (hpositive : 0 < modulus) :
    DenseSystemSolution modulus
      (cosetGeneratorKernelDenseSystem modulus coset)
      (List.replicate coset.2.2.length 0) := by
  refine ⟨cosetGeneratorKernelDenseSystem_valid
      modulus coset hpositive,
    by simp [cosetGeneratorKernelDenseSystem], ?_, ?_⟩
  · intro value hvalue
    have : value = 0 := by
      simpa using (List.mem_replicate.mp hvalue).2
    subst value
    exact hpositive
  · intro row hrow
    obtain ⟨coordinate, rfl⟩ := List.mem_ofFn.mp hrow
    simp [denseCyclicRowValue,
      cosetGeneratorKernelDenseSystem]

/-- The fixed-prime-power standard-TM2 source count for relations
among the printed generators. -/
noncomputable def primePowerCosetGeneratorKernelCountProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program CosetWord ℕ cosetEncoding N_finiteNetworkCyclicSmithGeneratorKernelPrimePowerCount :=
  (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
    hpositive).comp
      (cosetGeneratorKernelDenseSystemProgram (p ^ exponent))

/-- The prime power kernel count program counts the kernel from the zero-seed trace. -/
@[simp] theorem primePowerCosetGeneratorKernelCountProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (coset : CosetWord) :
    (primePowerCosetGeneratorKernelCountProgram p exponent
      hpositive).run coset =
      (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
        hpositive).run
          ((cosetGeneratorKernelDenseSystemProgram
            (p ^ exponent)).run coset) := by
  simp only [primePowerCosetGeneratorKernelCountProgram,
    Program.comp_run]

/-- The paid prime-power count is exactly the typed kernel
cardinality of the same physical generator list. Numeric entries
may exceed this modulus because the machine reduces them itself. -/
theorem primePowerCosetGeneratorKernelCountProgram_exact
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent)
    (coset : CosetWord)
    (hwidth : coset.2.1.length = coset.1) :
    letI : NeZero (p ^ exponent) :=
      ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
    (primePowerCosetGeneratorKernelCountProgram p exponent
      (pow_pos hp.pos exponent)).run coset =
      Fintype.card
        (cosetTypedGeneratorHom (p ^ exponent) coset).ker := by
  letI : NeZero (p ^ exponent) :=
    ⟨Nat.ne_of_gt (pow_pos hp.pos exponent)⟩
  let system := cosetGeneratorKernelDenseSystem
    (p ^ exponent) coset
  let witness : CanonicalLabelWord
      (p ^ exponent) system.1 :=
    ⟨List.replicate coset.2.2.length 0, by
      constructor
      · simp [system, cosetGeneratorKernelDenseSystem]
      · intro value hvalue
        have : value = 0 := by
          simpa using (List.mem_replicate.mp hvalue).2
        subst value
        exact pow_pos hp.pos exponent⟩
  have hwitness : DenseSystemSolution (p ^ exponent)
      system witness.val :=
    cosetGeneratorKernelDenseSystem_zero_solution
      (p ^ exponent) coset (pow_pos hp.pos exponent)
  calc
    (primePowerCosetGeneratorKernelCountProgram p exponent
        (pow_pos hp.pos exponent)).run coset =
      (denseZeroSeedTraceDiagonalKernelCountProgram p exponent
        (pow_pos hp.pos exponent)).run system := by
      rw [primePowerCosetGeneratorKernelCountProgram_run,
        cosetGeneratorKernelDenseSystemProgram_exact
          (p ^ exponent) coset hwidth]
    _ = Nat.card {word : CanonicalLabelWord
        (p ^ exponent) system.1 //
          DenseSystemSolution (p ^ exponent)
            system word.val} :=
      denseZeroSeedTraceDiagonalKernelCountProgram_exact_solutions
        p exponent hp hexponent system
        (cosetGeneratorKernelDenseSystem_valid
          (p ^ exponent) coset (pow_pos hp.pos exponent))
        witness hwitness
    _ = Fintype.card
        (cosetTypedGeneratorHom (p ^ exponent) coset).ker := by
      exact (cosetGeneratorKernel_card_eq_denseSolutions
        (p ^ exponent) coset
          (pow_pos hp.pos exponent)).symm

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
