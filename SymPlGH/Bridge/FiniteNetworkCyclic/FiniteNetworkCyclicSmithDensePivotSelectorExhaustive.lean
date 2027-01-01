module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocate

/-!
# Exhaustive active-block search for prime-power dense systems

For canonical residues modulo a fixed positive prime power, the
selector's exponent sentinel occurs exactly when every active matrix
coefficient is zero. A strict result supplies the minimum-valuation
nonzero pivot used by the relocation program.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- The physical selector returns a strict valuation exactly when
the active block contains a nonzero coefficient. -/
theorem densePivotSelectProgram_found_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    ((densePivotSelectProgram p exponent).run
        (start, system)).1 < exponent ↔
      ∃ (row : ℕ) (hrow : row < system.2.length)
        (column : ℕ)
        (hcolumn : column < system.2[row].1.length),
          start ≤ row ∧ start ≤ column ∧
            system.2[row].1[column] ≠ 0 := by
  constructor
  · intro hfound
    obtain ⟨row, hrow, column, hcolumn,
        _, hrowActive, hcolumnActive,
        hnonzero, _, _⟩ :=
      densePivotSelectProgram_minimal p exponent start
        system hvalid hfound
    exact ⟨row, hrow, column, hcolumn,
      hrowActive, hcolumnActive, hnonzero⟩
  · rintro ⟨row, hrow, column, hcolumn,
      hrowActive, hcolumnActive, hnonzero⟩
    have hrowValid := hvalid.2 system.2[row]
      (List.getElem_mem hrow)
    have hbound : system.2[row].1[column] < p ^ exponent :=
      hrowValid.2.2 _ (List.getElem_mem hcolumn)
    have hvaluation :=
      (canonicalPrimePowerEntry_unitFactor p exponent
        system.2[row].1[column] hp hexponent
        hnonzero hbound).1
    have hminimum := densePivotMinimum_le_active
      p exponent start system hvalid row column hrow hcolumn
        hrowActive hcolumnActive
    have hresult :
        ((densePivotSelectProgram p exponent).run
          (start, system)).1 =
            densePivotMinimum p exponent start system := by
      simp [densePivotSelectProgram_run,
        densePivotMinimum, densePivotTagged]
    rw [hresult]
    exact lt_of_le_of_lt hminimum hvaluation

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
