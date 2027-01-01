module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotColumnTraceSolution
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepReplayProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocateCosetCorrect

/-!
# One paid Smith pivot and its exact label transcript

The printed inverse controls transport the solution predicate from
the physical pivot output to the input matrix. This is independent
of the paired coset's represented solutions.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- One selected pivot, including its no-pivot branch, transports
all canonical labels by the printed inverse column controls. -/
theorem densePivotStepProgram_replay_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (labels : List ℕ)
    (hlength : labels.length = system.1)
    (hbound : ∀ label ∈ labels, label < p ^ exponent) :
    DenseSystemSolution (p ^ exponent)
      ((densePivotStepProgram p exponent).run
        (start, (system, coset))).2.1 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (stateAfter
          (fun pair : List ℕ × DensePivotReplayEntry =>
            inverseColumnReplayLabelStep (p ^ exponent)
              pair.1 pair.2)
          labels ((densePivotStepReplayProgram p exponent).run
            (start, system))) := by
  let relocated := (densePivotRelocateCosetProgram p exponent).run
    (start, (system, coset))
  have hrelocatedMatrix : relocated.2.1 =
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 := by
    simp [relocated, densePivotRelocateCosetProgram_run,
      densePivotRelocateCoset]
  have hselection : relocated.1 =
      (densePivotSelectProgram p exponent).run
        (start, system) := by
    simp [relocated, densePivotRelocateCosetProgram_run,
      densePivotRelocateCoset]
  by_cases hfound :
      ((densePivotSelectProgram p exponent).run
        (start, system)).1 < exponent
  · obtain ⟨_, hrelocatedValid, hrelocatedCoset,
        hrelocatedWidth, hrelocatedCosetWidth⟩ :=
      densePivotRelocateCosetProgram_success_valid
        p exponent start system coset hvalid hcoset hwidth hfound
    obtain ⟨row, hrow, column, hcolumn, hentry,
        hrowActive, hcolumnActive, _, _, _⟩ :=
      densePivotSelectProgram_minimal p exponent start
        system hvalid hfound
    have hrowWidth := (hvalid.2 system.2[row]
      (List.getElem_mem hrow)).1
    have hcolumnWidth : column < system.1 := by
      rw [← hrowWidth]
      exact hcolumn
    have hstartWidth : start < system.1 :=
      lt_of_le_of_lt hcolumnActive hcolumnWidth
    have hrelocatedShape := densePivotRelocateProgram_success_shape
      p exponent start system hfound
    have hstartRow : start < relocated.2.1.2.length := by
      rw [hrelocatedMatrix, hrelocatedShape.2]
      exact lt_of_le_of_lt hrowActive hrow
    have hstartColumn : start < relocated.2.1.1 := by
      rw [hrelocatedWidth]
      exact hstartWidth
    let rowSystem := ((denseClearRowSuffixProgram p exponent).run
      (start, relocated.2.1)).2.2
    obtain ⟨hrowValid, hrowWidth, hrowCount⟩ :=
      denseClearRowSuffixProgram_valid_shape
        p exponent start relocated.2.1 hrelocatedValid
          hstartRow hstartColumn
    have hrowStart : start < rowSystem.2.length := by
      rw [hrowCount]
      exact hstartRow
    have hrowColumn : start < rowSystem.1 := by
      rw [hrowWidth]
      exact hstartColumn
    have hrowCosetWidth : relocated.2.2.1 = rowSystem.1 := by
      rw [hrowWidth, hrelocatedCosetWidth]
    have hcol := denseClearColumnSuffixProgram_replay_solution_iff
      p exponent start rowSystem relocated.2.2 hrowValid
        hrelocatedCoset hrowCosetWidth hrowStart hrowColumn
        labels (hlength.trans (hrelocatedWidth.symm.trans
          hrowWidth.symm)) hbound
    dsimp only at hcol
    have hrowSol := denseClearRowSuffixProgram_solution_iff
      p exponent start relocated.2.1 hrelocatedValid
        hstartRow hstartColumn
    have hshearsEq := densePivotColumnReplayProgram_rowSuffix_eq
      p exponent start relocated.2.1 hrelocatedValid
        hstartRow hstartColumn
    have hshearsValid := densePivotColumnReplayProgram_entries_valid
      p exponent start relocated.2.1 hrelocatedValid
        hstartRow hstartColumn
    have htranscriptValid : ∀ entry ∈
        (densePivotColumnReplayProgram p exponent).run
          (start, relocated.2.1),
        InverseColumnReplayEntryValid relocated.2.2.1 entry := by
      intro entry hmem
      rw [hrelocatedCosetWidth]
      exact hshearsValid entry hmem
    obtain ⟨hlabelsLength, hlabelsBound⟩ :=
      inverseColumnReplayLabels_valid (p ^ exponent)
        relocated.2.2 hrelocatedCoset labels
        (hlength.trans (hrelocatedWidth.symm.trans
          hrelocatedCosetWidth.symm)) hbound
        ((densePivotColumnReplayProgram p exponent).run
          (start, relocated.2.1)) htranscriptValid
    have hswap := densePivotRelocate_replay_solution_iff
      p exponent start system hvalid hfound _
        (hlabelsLength.trans
          (hrelocatedCosetWidth.trans hrelocatedWidth))
        hlabelsBound
    dsimp only at hswap
    rw [← hrelocatedMatrix] at hswap
    rw [densePivotStepProgram_success_run
      p exponent start system coset hfound]
    rw [hcol]
    rw [hshearsEq]
    have hselectionMatrix :
        ((densePivotRelocateProgram p exponent).run
          (start, system)).1 =
        (densePivotSelectProgram p exponent).run
          (start, system) := by
      rw [densePivotRelocateProgram_run]
      rfl
    rw [densePivotStepReplayProgram_run,
      hselectionMatrix, ite_eq_left hfound,
      stateAfter_append_singleton]
    exact (hrowSol _).trans hswap
  · rw [densePivotStepProgram_no_pivot
      p exponent start system coset hfound]
    rw [densePivotStepReplayProgram_run]
    have hselectionMatrix :
        ((densePivotRelocateProgram p exponent).run
          (start, system)).1 =
        (densePivotSelectProgram p exponent).run
          (start, system) := by
      rw [densePivotRelocateProgram_run]
      rfl
    rw [hselectionMatrix, ite_eq_right hfound]
    rfl

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
