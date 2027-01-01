module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseSweepOther

/-!
# Selected dense Smith pivot in paired coordinates

The paired relocation carries the exact matrix pivot selected by the
minimum-valuation search. Its nonzero and valuation properties are
read from that literal placement.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A successful paired relocation puts the selected nonzero
coefficient at the active diagonal position. -/
theorem densePivotRelocateCosetProgram_success_pivot
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let result := (densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))
    ((result.2.1.2[start]?.getD ([], 0)).1[start]?.getD 0) =
        result.1.2.2.2 ∧
      result.1.2.2.2 ≠ 0 ∧
      truncatedPVal p exponent result.1.2.2.2 =
        result.1.1 := by
  have hsystem :
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).2.1 =
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 := by
    rw [densePivotRelocateCosetProgram_run]
    rfl
  have hselection :
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).1 =
      (densePivotSelectProgram p exponent).run
        (start, system) := by
    rw [densePivotRelocateCosetProgram_run]
    rfl
  have hpivot := densePivotRelocateProgram_pivot p exponent
    start system hvalid hfound
  obtain ⟨row, hrow, column, hcolumn, hentry,
      _, _, _, hvaluation, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  dsimp only at hpivot ⊢
  rw [hsystem, hselection]
  refine ⟨hpivot.1, hpivot.2, ?_⟩
  rw [hentry]
  exact hvaluation

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
