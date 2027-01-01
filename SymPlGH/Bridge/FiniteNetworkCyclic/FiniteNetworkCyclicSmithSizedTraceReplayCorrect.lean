module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceReplayCorrect

/-!
# Exact sized Smith solver at a fixed prime power

The source-paid sparse checker, dense normalization, zero seed,
Smith trace fold, diagonal solver, and inverse replay together
satisfy the complete `SizedSolver` contract.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The source-paid zero seed does not alter the exact rejection
criterion for a valid dense input. -/
theorem denseZeroSeedTraceDiagonalReplayProgram_none_iff
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    (denseZeroSeedTraceDiagonalReplayProgram p exponent
      hpositive).run system = none ↔
        ¬ ∃ labels : List ℕ,
          DenseSystemSolution (p ^ exponent) system labels := by
  rw [denseZeroSeedTraceDiagonalReplayProgram_run]
  have hseed := (denseZeroSeedCosetProgram_valid
    (p ^ exponent) system hpositive).2
  rw [denseZeroSeedCosetProgram_run] at hseed
  exact densePivotTraceDiagonalReplayProgram_none_iff
    p exponent hpositive system
      (system.1, (List.replicate system.1 0, []))
      hp hexponent hvalid hseed rfl

/-- On a valid dense input, the source-paid zero-seed result
represents every original numeric solution exactly. -/
theorem denseZeroSeedTraceDiagonalReplayProgram_someExact
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrun : (denseZeroSeedTraceDiagonalReplayProgram p exponent
      hpositive).run system = some output)
    (labels : List ℕ) :
    CosetContains (p ^ exponent) output labels ↔
      DenseSystemSolution (p ^ exponent) system labels := by
  rw [denseZeroSeedTraceDiagonalReplayProgram_run] at hrun
  have hseed := (denseZeroSeedCosetProgram_valid
    (p ^ exponent) system hpositive).2
  rw [denseZeroSeedCosetProgram_run] at hseed
  exact densePivotTraceDiagonalReplayProgram_someExact
    p exponent hpositive system
      (system.1, (List.replicate system.1 0, [])) output
      hp hexponent hvalid hseed rfl hrun labels

/-- The guarded sparse solver rejects exactly when the source
has no numeric solution, including malformed source words. -/
theorem sizedPivotTraceDiagonalReplayProgram_none_iff
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent) :
    (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system = none ↔
        ¬ ∃ labels : List ℕ,
          SystemSolution (p ^ exponent) system labels := by
  by_cases hvalid : SystemValid (p ^ exponent) system
  · rw [sizedPivotTraceDiagonalReplayProgram_validRun
      p exponent hpositive system hvalid]
    rw [denseZeroSeedTraceDiagonalReplayProgram_none_iff
      p exponent hpositive
      (denseCyclicSystem (p ^ exponent) system)
      hp hexponent
      (denseCyclicSystem_valid (p ^ exponent) system hvalid)]
    apply not_congr
    apply exists_congr
    intro labels
    exact denseCyclicSystem_solution_iff
      (p ^ exponent) system hvalid labels
  · rw [sizedPivotTraceDiagonalReplayProgram_invalid
      p exponent hpositive system hvalid]
    simp only [true_iff]
    rintro ⟨labels, hsolution⟩
    exact hvalid hsolution.1

/-- A successful sparse run represents precisely the source
system's solutions at every numeric label list. -/
theorem sizedPivotTraceDiagonalReplayProgram_someExact
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord) (output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hrun : (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system = some output)
    (labels : List ℕ) :
    CosetContains (p ^ exponent) output labels ↔
      SystemSolution (p ^ exponent) system labels := by
  have hvalid : SystemValid (p ^ exponent) system := by
    by_contra hinvalid
    rw [sizedPivotTraceDiagonalReplayProgram_invalid
      p exponent hpositive system hinvalid] at hrun
    cases hrun
  rw [sizedPivotTraceDiagonalReplayProgram_validRun
    p exponent hpositive system hvalid] at hrun
  exact (denseZeroSeedTraceDiagonalReplayProgram_someExact
    p exponent hpositive
      (denseCyclicSystem (p ^ exponent) system) output
      hp hexponent
      (denseCyclicSystem_valid (p ^ exponent) system hvalid)
      hrun labels).trans
        (denseCyclicSystem_solution_iff
          (p ^ exponent) system hvalid labels)

/-- A standard polynomial-time solver for every dimension-paid
fixed prime-power cyclic system. -/
noncomputable def cyclicSizedPrimePowerSolver
    (p exponent : ℕ) (hp : p.Prime)
    (hexponent : 0 < exponent) : SizedSolver (p ^ exponent) where
  positive := pow_pos hp.pos _
  solve := sizedPivotTraceDiagonalReplayProgram p exponent
    (pow_pos hp.pos _)
  noneIff := by
    intro system
    exact sizedPivotTraceDiagonalReplayProgram_none_iff
      p exponent (pow_pos hp.pos _) system hp hexponent
  someValid := by
    intro system output hrun
    exact sizedPivotTraceDiagonalReplayProgram_someValid
      p exponent (pow_pos hp.pos _) system output
        hp hexponent hrun
  someExact := by
    intro system output hrun labels
    exact sizedPivotTraceDiagonalReplayProgram_someExact
      p exponent (pow_pos hp.pos _) system output
        hp hexponent hrun labels

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
