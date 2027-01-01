module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweep

/-!
# Invariants of the dense pivot-column row sweep

For a physical target list strictly after the pivot row, each
ordinary fold state has the same pivot index, canonical fixed-width
rows, the same numeric solution set, the processed-block separation,
and the active common-factor condition. The capped standard TM2
agrees with this fold under its stated prefix-size hypothesis.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The declared width and physical row count do not change under
one dense target-row update. -/
theorem denseClearRowAt_shape
    (p exponent start target : ℕ)
    (system : DenseSystemWord) :
    (denseClearRowAt p exponent start target system).2.1 = system.1 ∧
      (denseClearRowAt p exponent start target system).2.2.length =
        system.2.length := by
  simp [denseClearRowAt, denseSelectedAddSystem]

/-- Every ordinary fold state satisfies the algebraic invariants
needed to continue clearing the same pivot column. -/
theorem denseClearRowFold_invariants
    (p exponent divisor start : ℕ)
    (system : DenseSystemWord)
    (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hdivisor : divisor ∣ p ^ exponent)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.2.length)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hcommon : DenseActiveDivisible divisor start system) :
    ∃ output : DenseSystemWord,
      foldWords (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets) = (start, output) ∧
      DenseSystemValid (p ^ exponent) output ∧
      (output.1 = system.1 ∧
        output.2.length = system.2.length) ∧
      DenseProcessedBlockSeparated start output ∧
      DenseActiveDivisible divisor start output ∧
      (∀ labels : List ℕ,
        DenseSystemSolution (p ^ exponent) output labels ↔
          DenseSystemSolution (p ^ exponent) system labels) := by
  induction targets generalizing system with
  | nil =>
      exact ⟨system, rfl, hvalid, ⟨rfl, rfl⟩,
        hseparated, hcommon,
        fun _ => Iff.rfl⟩
  | cons target rest ih =>
      have htarget := htargets target (by simp)
      have hrest : ∀ next ∈ rest,
          start < next ∧ next < system.2.length := by
        intro next hnext
        exact htargets next (by simp [hnext])
      let changed := (denseClearRowAt p exponent start target system).2
      have hshape := denseClearRowAt_shape p exponent start target system
      have hchangedValid : DenseSystemValid (p ^ exponent) changed := by
        exact denseSelectedAddSystem_valid (p ^ exponent)
          (denseClearRowAt p exponent start target system).1
          start target system hvalid
      have hchangedRow : start < changed.2.length := by
        simpa [changed, hshape.2] using hstartRow
      have hchangedColumn : start < changed.1 := by
        simpa [changed, hshape.1] using hstartColumn
      have hchangedTargets : ∀ next ∈ rest,
          start < next ∧ next < changed.2.length := by
        intro next hnext
        have h := hrest next hnext
        simpa [changed, hshape.2] using h
      have hchangedSeparated :
          DenseProcessedBlockSeparated start changed :=
        denseClearRowAt_separated p exponent start target
          system hvalid hstartRow htarget.2 htarget.1 hseparated
      have hchangedCommon :
          DenseActiveDivisible divisor start changed :=
        denseClearRowAt_activeDivisible p exponent divisor
          start target system hvalid hdivisor hstartRow
          htarget.2 (Nat.le_of_lt htarget.1) hcommon
      obtain ⟨output, hfold, houtValid, houtShape,
          houtSeparated,
          houtCommon, houtSolution⟩ :=
        ih changed hchangedValid hchangedRow
          hchangedColumn hchangedTargets hchangedSeparated
          hchangedCommon
      refine ⟨output, ?_, houtValid, ?_, houtSeparated,
        houtCommon, ?_⟩
      · change foldWords
          (denseClearRowFoldStepProgram p exponent).run
            ((denseClearRowFoldStepProgram p exponent).run
              ((start, system), target), rest) = _
        rw [denseClearRowFoldStepProgram_run p exponent start
          target system hvalid hstartRow htarget.2 hstartColumn]
        exact hfold
      · exact ⟨houtShape.1.trans hshape.1,
          houtShape.2.trans hshape.2⟩
      · intro labels
        have hstep := (denseClearRowAtProgram_valid_solution_iff
          p exponent start target system hvalid hstartRow
          (Nat.ne_of_lt htarget.1) htarget.2 hstartColumn
          labels).2
        exact (houtSolution labels).trans (by
          rw [denseClearRowAtProgram_run p exponent start target
            system hvalid hstartRow htarget.2 hstartColumn] at hstep
          exact hstep)

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
