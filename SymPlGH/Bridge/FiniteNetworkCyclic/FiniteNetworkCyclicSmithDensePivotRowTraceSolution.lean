module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseClearRowSweepSourceProgram

/-!
# Dense Smith row sweep preserves numeric solutions

The physical row sweep edits only equations. Its exact solution-set
law uses the checked one-row algebra and canonical shape of every
prefix, without a common-divisor or coset-solution premise.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every distinct physical suffix-row update preserves the whole
numeric solution predicate on the same label word. -/
theorem denseClearRowFold_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord) (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.2.length)
    (labels : List ℕ) :
    let output := foldWords
      (denseClearRowFoldStepProgram p exponent).run
        ((start, system), targets)
    DenseSystemSolution (p ^ exponent) output.2 labels ↔
      DenseSystemSolution (p ^ exponent) system labels := by
  induction targets using List.reverseRecOn with
  | nil => rfl
  | @append_singleton previous target ih =>
      have hprevious : ∀ row ∈ previous,
          start < row ∧ row < system.2.length := by
        intro row hmem
        exact htargets row (by simp [hmem])
      have htarget := htargets target (by simp)
      obtain ⟨current, hfold, hcurrentValid,
        hcurrentWidth, hcurrentRows⟩ :=
        denseClearRowFold_valid_shape p exponent start system
          previous hvalid hstartRow hstartColumn
          (fun row hmem => (hprevious row hmem).2)
      have hcurrentStart : start < current.2.length := by
        rw [hcurrentRows]
        exact hstartRow
      have hcurrentTarget : target < current.2.length := by
        rw [hcurrentRows]
        exact htarget.2
      have hcurrentColumn : start < current.1 := by
        rw [hcurrentWidth]
        exact hstartColumn
      have hstep := (denseClearRowAtProgram_valid_solution_iff
        p exponent start target current hcurrentValid
          hcurrentStart (Nat.ne_of_lt htarget.1)
          hcurrentTarget hcurrentColumn labels).2
      rw [denseClearRowAtProgram_run p exponent start target
        current hcurrentValid hcurrentStart hcurrentTarget
        hcurrentColumn] at hstep
      have hpreviousSolution := ih hprevious
      rw [hfold] at hpreviousSolution
      rw [show foldWords
          (denseClearRowFoldStepProgram p exponent).run
          ((start, system), previous ++ [target]) =
          (denseClearRowFoldStepProgram p exponent).run
            (foldWords (denseClearRowFoldStepProgram
              p exponent).run ((start, system), previous), target) from by
            simp [foldWords, List.foldl_append]]
      rw [hfold]
      rw [denseClearRowFoldStepProgram_run p exponent start target
        current hcurrentValid hcurrentStart hcurrentTarget
          hcurrentColumn]
      exact hstep.trans hpreviousSolution

/-- The source-paid complete row suffix program preserves all
numeric solutions, without a pivot-divisibility hypothesis. -/
theorem denseClearRowSuffixProgram_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (labels : List ℕ) :
    DenseSystemSolution (p ^ exponent)
      (((denseClearRowSuffixProgram p exponent).run
        (start, system)).2.2) labels ↔
      DenseSystemSolution (p ^ exponent) system labels := by
  rw [denseClearRowSuffixProgram_run p exponent start system
    hvalid hstartRow hstartColumn]
  exact denseClearRowFold_solution_iff p exponent start system
    (denseSuffixRowTargetsProgram.run (start, system.2))
      hvalid hstartRow hstartColumn
      (fun target hmem => denseSuffixRowTargetsProgram_bounds
        start system.2 target hmem) labels

/-- Canonical width and physical row count also survive the same
source-paid row sweep without a common-factor premise. -/
theorem denseClearRowSuffixProgram_valid_shape
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    let output := ((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2
    DenseSystemValid (p ^ exponent) output ∧
      output.1 = system.1 ∧
      output.2.length = system.2.length := by
  obtain ⟨output, hfold, houtValid, hwidth, hrows⟩ :=
    denseClearRowFold_valid_shape p exponent start system
      (denseSuffixRowTargetsProgram.run (start, system.2))
      hvalid hstartRow hstartColumn
      (fun target hmem =>
        (denseSuffixRowTargetsProgram_bounds
          start system.2 target hmem).2)
  rw [denseClearRowSuffixProgram_run p exponent start system
    hvalid hstartRow hstartColumn, hfold]
  exact ⟨houtValid, hwidth, hrows⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
