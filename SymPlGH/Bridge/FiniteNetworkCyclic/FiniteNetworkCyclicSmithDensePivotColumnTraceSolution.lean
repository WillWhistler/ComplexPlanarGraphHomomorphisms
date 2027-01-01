module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSolutionStep
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotColumnScalarStable
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRowTraceSolution

/-!
# Dense Smith column sweep and recorded label transport

Each physical column clear has a recorded source-paid inverse
operation. The matrix solution predicate follows the same label
operation independently of the paired coset's contents.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The paired column client has the same matrix-solution transport
as its recorded source-paid shear. The coset is only carried along. -/
theorem denseClearColumnFoldStep_replay_solution_iff
    (p exponent start target : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htarget : target < system.1)
    (hdistinct : start ≠ target)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    let result := (denseClearColumnFoldStepProgram p exponent).run
      ((start, (system, coset)), target)
    DenseSystemSolution (p ^ exponent) result.2.1 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (inverseColumnReplayLabelStep (p ^ exponent) labels
          (false, (((denseClearColumnAt p exponent start target
            system).1, start), target))) := by
  rw [denseClearColumnFoldStepProgram_run p exponent start target
    system coset hvalid hrow hstart htarget]
  have hstep := denseClearColumnAt_replay_solution_iff
    p exponent start target system hvalid hrow hstart htarget
      hdistinct labels hlength hbound
  rw [denseClearColumnAtProgram_run p exponent start target
    system hvalid hrow hstart htarget] at hstep
  exact hstep

/-- The inverse shear recorded for one physical target, calculated
from the original pivot row. -/
noncomputable def denseClearColumnReplayEntry
    (p exponent start target : ℕ)
    (system : DenseSystemWord) : DensePivotReplayEntry :=
  (false, (((denseClearColumnAt p exponent start target system).1,
    start), target))

/-- The full column fold transports matrix solutions by the
reverse-ordered list of shears printed from its initial pivot row.
No matrix/coset solution relation is assumed. -/
theorem denseClearColumnFold_replay_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (targets : List ℕ)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (htargets : ∀ target ∈ targets,
      start < target ∧ target < system.1)
    (hnodup : targets.Nodup)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    let output := foldWords
      (denseClearColumnFoldStepProgram p exponent).run
        ((start, (system, coset)), targets)
    DenseSystemSolution (p ^ exponent) output.2.1 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (stateAfter
          (fun pair : List ℕ × DensePivotReplayEntry =>
            inverseColumnReplayLabelStep (p ^ exponent)
              pair.1 pair.2)
          labels ((targets.map
            (fun target => denseClearColumnReplayEntry
              p exponent start target system)).reverse)) := by
  induction targets using List.reverseRecOn generalizing labels with
  | nil => simp [foldWords, stateAfter]
  | @append_singleton previous target ih =>
      have hprevious : ∀ column ∈ previous,
          start < column ∧ column < system.1 := by
        intro column hmem
        exact htargets column (by simp [hmem])
      have htarget := htargets target (by simp)
      have hpreviousNodup : previous.Nodup :=
        (List.nodup_append.mp hnodup).1
      have hnew : target ∉ previous := by
        intro hmem
        exact (List.nodup_append.mp hnodup).2.2 target
          hmem target (by simp) rfl
      obtain ⟨currentSystem, currentCoset, hfold,
        hcurrentValid, hcurrentCoset, hcurrentWidth,
        hcurrentRows, hcosetWidth, _⟩ :=
        denseClearColumnFold_valid_shape p exponent start
          system coset previous hvalid hcoset hwidth hrow
            hstart hprevious
      have hscalar := denseClearColumnFold_scalar_stable
        p exponent start target system coset previous
          hvalid hcoset hwidth hrow hstart htarget.2
          hprevious hnew
      rw [hfold] at hscalar
      have hcurrentRow : start < currentSystem.2.length := by
        rw [hcurrentRows]
        exact hrow
      have hcurrentStart : start < currentSystem.1 := by
        rw [hcurrentWidth]
        exact hstart
      have hcurrentTarget : target < currentSystem.1 := by
        rw [hcurrentWidth]
        exact htarget.2
      have hcurrentDistinct : start ≠ target :=
        Nat.ne_of_lt htarget.1
      let entry : DensePivotReplayEntry :=
        denseClearColumnReplayEntry p exponent start target system
      have hentry : InverseColumnReplayEntryValid
          currentCoset.1 entry := by
        rw [hcosetWidth, hwidth]
        exact ⟨hstart, htarget.2,
          fun _ => hcurrentDistinct⟩
      have hlabelValid := inverseColumnReplayLabelStep_valid
        (p ^ exponent) currentCoset hcurrentCoset labels
        (by rw [hcosetWidth, hwidth]; exact hlength)
        hbound entry hentry
      have hlabelLength :
          (inverseColumnReplayLabelStep
            (p ^ exponent) labels entry).length = system.1 := by
        exact hlabelValid.1.trans (hcosetWidth.trans hwidth)
      have hIH := ih hprevious hpreviousNodup
        (inverseColumnReplayLabelStep
          (p ^ exponent) labels entry)
        hlabelLength hlabelValid.2
      rw [hfold] at hIH
      have hstep := denseClearColumnFoldStep_replay_solution_iff
        p exponent start target currentSystem currentCoset
        hcurrentValid hcurrentRow hcurrentStart
        hcurrentTarget hcurrentDistinct labels
        (hlength.trans hcurrentWidth.symm) hbound
      rw [hscalar] at hstep
      change DenseSystemSolution (p ^ exponent)
          ((denseClearColumnFoldStepProgram p exponent).run
            ((start, (currentSystem, currentCoset)), target)).2.1
            labels ↔
        DenseSystemSolution (p ^ exponent) currentSystem
          (inverseColumnReplayLabelStep
            (p ^ exponent) labels entry) at hstep
      simp only [List.map_append, List.reverse_append,
        List.map_singleton, List.reverse_singleton,
        List.singleton_append]
      rw [show foldWords
          (denseClearColumnFoldStepProgram p exponent).run
          ((start, (system, coset)), previous ++ [target]) =
          (denseClearColumnFoldStepProgram p exponent).run
            (foldWords (denseClearColumnFoldStepProgram
              p exponent).run
                ((start, (system, coset)), previous), target) from by
            simp [foldWords, List.foldl_append]]
      rw [hfold]
      change DenseSystemSolution (p ^ exponent) currentSystem
          (inverseColumnReplayLabelStep
            (p ^ exponent) labels entry) ↔
        DenseSystemSolution (p ^ exponent) system
          (stateAfter
            (fun pair : List ℕ × DensePivotReplayEntry =>
              inverseColumnReplayLabelStep (p ^ exponent)
                pair.1 pair.2)
            labels
            (entry :: (previous.map
              (fun column => denseClearColumnReplayEntry
                p exponent start column system)).reverse)) at hIH
      exact hstep.trans hIH

/-- The costed complete suffix-column program has the same
seed-independent solution transport as its physically printed
inverse shear transcript. -/
theorem denseClearColumnSuffixProgram_replay_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hrow : start < system.2.length)
    (hstart : start < system.1)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    let output := (denseClearColumnSuffixProgram p exponent).run
      (start, (system, coset))
    DenseSystemSolution (p ^ exponent) output.2.2.1 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (stateAfter
          (fun pair : List ℕ × DensePivotReplayEntry =>
            inverseColumnReplayLabelStep (p ^ exponent)
              pair.1 pair.2)
          labels ((densePivotColumnReplayProgram p exponent).run
            (start, system))) := by
  rw [denseClearColumnSuffixProgram_run p exponent start system
    coset hvalid hcoset hwidth hrow hstart]
  rw [densePivotColumnReplayProgram_run p exponent start
    system hvalid hrow hstart]
  have htargets : ∀ target ∈
      denseSuffixColumnTargetsProgram.run (start, system.1),
      start < target ∧ target < system.1 := by
    intro target hmem
    exact denseSuffixColumnTargetsProgram_bounds
      start system.1 target hmem
  have hnodup := denseSuffixColumnTargetsProgram_nodup
    start system.1
  have h := denseClearColumnFold_replay_solution_iff
    p exponent start system coset
      (denseSuffixColumnTargetsProgram.run (start, system.1))
      hvalid hcoset hwidth hrow hstart htargets hnodup
      labels hlength hbound
  simpa only [denseClearColumnReplayEntry] using h

/-- The paid row sweep preserves the pivot row, so a column
transcript printed before that sweep equals the transcript printed
from its output. -/
theorem densePivotColumnReplayProgram_rowSuffix_eq
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrow : start < system.2.length)
    (hstart : start < system.1) :
    let rowSystem := ((denseClearRowSuffixProgram p exponent).run
      (start, system)).2.2
    (densePivotColumnReplayProgram p exponent).run
      (start, rowSystem) =
        (densePivotColumnReplayProgram p exponent).run
          (start, system) := by
  let rowSystem := ((denseClearRowSuffixProgram p exponent).run
    (start, system)).2.2
  obtain ⟨hrowValid, hwidth, hrows⟩ :=
    denseClearRowSuffixProgram_valid_shape p exponent start
      system hvalid hrow hstart
  have hrowIndex : start < rowSystem.2.length := by
    rw [hrows]
    exact hrow
  have hstartIndex : start < rowSystem.1 := by
    rw [hwidth]
    exact hstart
  dsimp only
  rw [densePivotColumnReplayProgram_run p exponent start
    rowSystem hrowValid hrowIndex hstartIndex,
    densePivotColumnReplayProgram_run p exponent start
      system hvalid hrow hstart]
  rw [hwidth]
  congr 1
  apply List.map_congr_left
  intro target _
  have hscalar := denseClearRowSuffix_columnScalar_stable
    p exponent start target system hvalid hrow hstart
  rw [hscalar]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
