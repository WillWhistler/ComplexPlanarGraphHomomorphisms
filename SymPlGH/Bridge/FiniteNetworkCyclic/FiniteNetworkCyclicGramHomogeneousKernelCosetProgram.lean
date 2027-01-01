module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramHomogeneousSystemSemantic
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicGramRadicalCharacterCriterion

/-!
# Paid Smith generator coset for a Gram kernel

The complete physical Gram square is converted to a unary-dimension
homogeneous linear system and passed to the exact fixed-CRT
Smith solver. A square source always has the zero solution, so a
successful run prints a bounded coset of kernel generators.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Core
open scoped Classical

abbrev N_finiteNetworkCyclicGramHomogeneousKernelCosetProgram := natBitEncoding
abbrev FiniteNetworkCyclicGramHomogeneousKernelCosetProgram.NLL := listBitEncoding (listBitEncoding N_finiteNetworkCyclicGramHomogeneousKernelCosetProgram)
open FiniteNetworkCyclicGramHomogeneousKernelCosetProgram

/-- A fixed-modulus Smith/CRT program that prints one affine coset
for the homogeneous Gram kernel. -/
noncomputable def gramHomogeneousKernelCosetProgram
    (modulus : ℕ) (hpositive : 0 < modulus) :
    Program (List (List ℕ)) (Option CosetWord)
      NLL (optionBitEncoding cosetEncoding) :=
  (cyclicSizedAllPositiveSolver modulus hpositive).solve.comp
    (gramHomogeneousSystemProgram modulus)

/-- The kernel coset program runs the all-positive cyclic solver on the homogeneous Gram system of
    the rows. -/
@[simp] theorem gramHomogeneousKernelCosetProgram_run
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ)) :
    (gramHomogeneousKernelCosetProgram modulus
      hpositive).run rows =
      (cyclicSizedAllPositiveSolver modulus hpositive).solve.run
        (gramHomogeneousSystem modulus rows) := by
  simp [gramHomogeneousKernelCosetProgram]

/-- Every square physical Gram source has a successful Smith solve,
since its homogeneous system contains the zero coefficient vector. -/
theorem gramHomogeneousKernelCosetProgram_exists_some
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows,
      row.length = rows.length) :
    ∃ coset : CosetWord,
      (gramHomogeneousKernelCosetProgram modulus
        hpositive).run rows = some coset := by
  letI : NeZero modulus := ⟨Nat.ne_of_gt hpositive⟩
  let solver := cyclicSizedAllPositiveSolver modulus hpositive
  let system := gramHomogeneousSystem modulus rows
  have hzero : SystemSolution modulus system
      (List.ofFn fun i : Fin rows.length =>
        ((0 : Fin rows.length → ZMod modulus) i).val) := by
    exact (gramHomogeneousSystem_solution_iff_gramKernel
      modulus hpositive rows hshape 0).2 (by simp)
  cases hrun : solver.solve.run system with
  | none =>
      have hno := (solver.noneIff system).mp hrun
      exact False.elim (hno ⟨_, hzero⟩)
  | some coset =>
      exact ⟨coset, by
        simpa [solver, system,
          gramHomogeneousKernelCosetProgram_run]
          using hrun⟩

/-- A successful physical run has the exact Smith width and the
solver's complete coset semantics for the same source system. -/
theorem gramHomogeneousKernelCosetProgram_some_exact
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ)) (coset : CosetWord)
    (hrun : (gramHomogeneousKernelCosetProgram modulus
      hpositive).run rows = some coset) :
    coset.1 = rows.length ∧
      CosetValid modulus coset ∧
      ∀ labels : List ℕ,
        CosetContains modulus coset labels ↔
          SystemSolution modulus
            (gramHomogeneousSystem modulus rows) labels := by
  rw [gramHomogeneousKernelCosetProgram_run] at hrun
  let solver := cyclicSizedAllPositiveSolver modulus hpositive
  have hvalid := solver.someValid
    (gramHomogeneousSystem modulus rows) coset hrun
  exact ⟨hvalid.1, hvalid.2,
    solver.someExact
      (gramHomogeneousSystem modulus rows) coset hrun⟩

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

/-- The actual paid Smith output gives the complete radical
character test for a semantic quadratic phase whenever the accepted
Gram rows describe its radical preimage. Each printed generator is
tested once, with no independence assumption. -/
theorem gramHomogeneousKernelCosetProgram_radical_phase_iff
    (hphase : GroupCopyQuadraticPhase L phase)
    (modulus : ℕ) (hpositive : 0 < modulus)
    (rows : List (List ℕ))
    (hshape : ∀ row ∈ rows,
      row.length = rows.length)
    (coset : CosetWord)
    (hrun : (gramHomogeneousKernelCosetProgram modulus
      hpositive).run rows = some coset)
    (hwidth : coset.1 = rows.length)
    (lift : (Fin coset.1 → ZMod modulus) →+ L)
    (hliftSurjective : Function.Surjective lift)
    (hpreimage : ∀ coefficients : Fin coset.1 → ZMod modulus,
      gramTypedRowHom modulus coset.1 rows coefficients = 0 ↔
        lift coefficients ∈ hphase.radical) :
    (∀ r ∈ hphase.radical, phase r = 1) ↔
      ∀ index : Fin coset.2.2.length,
        phase (lift
          (cosetTypedGenerator modulus coset index)) = 1 := by
  rcases coset with ⟨width, offset, generators⟩
  dsimp at hwidth
  subst width
  let coset : CosetWord :=
    (rows.length, (offset, generators))
  let solver := cyclicSizedAllPositiveSolver modulus hpositive
  have hrunSolver : solver.solve.run
      (gramHomogeneousSystem modulus rows) = some coset := by
    simpa [solver, gramHomogeneousKernelCosetProgram_run]
      using hrun
  have hsemantic (coefficients :
      Fin coset.1 → ZMod modulus) :
      SystemSolution modulus
        (gramHomogeneousSystem modulus rows)
        (List.ofFn fun i => (coefficients i).val) ↔
        lift coefficients ∈ hphase.radical := by
    exact (gramHomogeneousSystem_solution_iff_gramKernel
      modulus hpositive rows hshape coefficients).trans
        (hpreimage coefficients)
  exact quadraticRadical_phase_one_iff_sizedSolver_generators
    hphase modulus solver (gramHomogeneousSystem modulus rows)
      coset hrunSolver lift hliftSurjective hsemantic

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
