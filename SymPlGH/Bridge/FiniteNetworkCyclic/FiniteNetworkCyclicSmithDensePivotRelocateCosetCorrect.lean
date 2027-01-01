module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocateCoset

/-!
# Correctness of paired dense pivot relocation

On a successful minimum-valuation selection, the matrix relocation
and coset coordinate swap use the same selected column. The matrix
and coset remain canonical and preserve their exact solution-set
equality when one is supplied at input.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured

/-- Successful paired relocation has the exact selected swap
transcript and preserves both canonical validity predicates. -/
theorem densePivotRelocateCosetProgram_success_valid
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let result := (densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))
    result.1 = (densePivotSelectProgram p exponent).run
        (start, system) ∧
      DenseSystemValid (p ^ exponent) result.2.1 ∧
      CosetValid (p ^ exponent) result.2.2 ∧
      result.2.1.1 = system.1 ∧
      result.2.2.1 = result.2.1.1 := by
  obtain ⟨row, hrow, column, hcolumn,
      hentry, hrowActive, hcolumnActive,
      _, _, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrow)
  have hcolumnWidth : column < system.1 := by
    rw [← hrowValid.1]
    exact hcolumn
  have hstartWidth : start < system.1 :=
    lt_of_le_of_lt hcolumnActive hcolumnWidth
  have hcosetColumn : column < coset.1 := by
    rw [hwidth]
    exact hcolumnWidth
  have hcosetStart : start < coset.1 := by
    rw [hwidth]
    exact hstartWidth
  have houtput :
      (densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset)) =
      ((densePivotSelectProgram p exponent).run (start, system),
        (((densePivotRelocateProgram p exponent).run
          (start, system)).2,
          swapCosetColumns column start coset)) := by
    rw [densePivotRelocateCosetProgram_run]
    unfold densePivotRelocateCoset
    change ((densePivotSelectProgram p exponent).run
      (start, system),
      (((densePivotRelocateProgram p exponent).run
        (start, system)).2,
        if ((densePivotSelectProgram p exponent).run
          (start, system)).1 < exponent then
            swapCosetColumns
              ((densePivotSelectProgram p exponent).run
                (start, system)).2.2.1 start coset
          else coset)) = _
    rw [ite_eq_left hfound, hentry]
  rw [houtput]
  refine ⟨rfl, densePivotRelocateProgram_valid p exponent
    start system hvalid hfound,
    swapCosetColumns_valid (p ^ exponent) column start
      coset hcoset hcosetColumn hcosetStart, ?_, ?_⟩
  · rw [densePivotRelocate_success_system p exponent start
      system hfound]
    rw [hentry]
    rfl
  · simp only [swapCosetColumns]
    rw [densePivotRelocate_success_system p exponent start
      system hfound, hentry]
    exact hwidth

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
