module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseZeroSeed
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSizedDiagonalSolver

/-!
# Sparse-input Smith fold and diagonal-coordinate solver

The program validates the original dimension-paid sparse word,
normalizes it to a physical dense matrix, prints a zero seed, runs the
paid prime-power pivot fold, and solves the resulting diagonal matrix.
The result remains in diagonal coordinates until the column transcript
is connected to inverse replay.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A total standard-TM2 sparse-input client at one fixed prime power.
Malformed sources return `none`. -/
noncomputable def sizedPivotFoldDiagonalProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding (optionBitEncoding cosetEncoding) := by
  let I := sizedSystemEncoding
  let O := optionBitEncoding cosetEncoding
  let valid : Program SystemWord Bool I boolBitEncoding :=
    cyclicSizedSystemValidProgram (p ^ exponent)
  let solved : Program SystemWord (Option CosetWord) I O :=
    (denseZeroSeedFoldDiagonalSolverProgram p exponent
      hpositive).comp (denseCyclicSystemProgram (p ^ exponent))
  let failed : Program SystemWord (Option CosetWord) I O :=
    constant I O none
  exact (selectByBool O).comp
    (valid.fanout (solved.fanout failed))

/-- The sized diagonal program runs the pivot fold on a valid system. -/
@[simp] theorem sizedPivotFoldDiagonalProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord) :
    (sizedPivotFoldDiagonalProgram p exponent hpositive).run
        system =
      if (cyclicSizedSystemValidProgram (p ^ exponent)).run system
      then (denseZeroSeedFoldDiagonalSolverProgram p exponent
        hpositive).run (denseCyclicSystem (p ^ exponent) system)
      else none := by
  simp [sizedPivotFoldDiagonalProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
