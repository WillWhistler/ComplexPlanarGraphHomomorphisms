module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePrincipalAgreement

/-!
# Principal-prefix agreement through paired pivot relocation

The selected row and column swaps stay inside the active suffix.
Their paired matrix output therefore leaves every processed
principal-square coefficient unchanged.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

attribute [local irreducible] densePivotRelocateCosetProgram
  densePivotRelocateProgram

/-- Successful paired relocation preserves every coefficient in
the earlier principal square. -/
theorem densePivotRelocateCosetProgram_principalAgreement
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    DensePrincipalAgreement start system
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).2.1 := by
  obtain ⟨row, hrow, column, hcolumn,
      hentry, hrowActive, hcolumnActive,
      _, _, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  have hstartRow : start < system.2.length :=
    lt_of_le_of_lt hrowActive hrow
  have hrowWidth := (hvalid.2 system.2[row]
    (List.getElem_mem hrow)).1
  have hcolumnWidth : column < system.1 := by
    rw [← hrowWidth]
    exact hcolumn
  have hstartWidth : start < system.1 :=
    lt_of_le_of_lt hcolumnActive hcolumnWidth
  let rowIndex : Fin system.2.length := ⟨row, hrow⟩
  let startRowIndex : Fin system.2.length :=
    ⟨start, hstartRow⟩
  let rowSwapped := denseSwapSystem row start system
  have hrowValid : DenseSystemValid (p ^ exponent)
      rowSwapped := by
    simpa only [denseSwapSystemProgram_run] using
      (denseSwapSystemProgram_valid_iff (p ^ exponent)
        row start system hrow hstartRow).2 hvalid
  have hrowAgreement : DensePrincipalAgreement start system
      rowSwapped :=
    denseSwapSystem_principalAgreement start system
      rowIndex startRowIndex hrowActive (le_refl _)
  have hcolumnAgreement : DensePrincipalAgreement start
      rowSwapped
      (denseSwapColumnSystem column start rowSwapped) :=
    denseSwapColumnSystem_principalAgreement
      (p ^ exponent) start rowSwapped hrowValid
        ⟨column, hcolumnWidth⟩ ⟨start, hstartWidth⟩
        hcolumnActive (le_refl _)
  have hsystem :
      ((densePivotRelocateCosetProgram p exponent).run
        (start, (system, coset))).2.1 =
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 := by
    rw [densePivotRelocateCosetProgram_run]
    rfl
  have hrelocate := densePivotRelocate_success_system
    p exponent start system hfound
  dsimp only at hrelocate
  rw [hentry] at hrelocate
  rw [hsystem, hrelocate]
  exact densePrincipalAgreement_trans start system rowSwapped
    (denseSwapColumnSystem column start rowSwapped)
      hrowAgreement hcolumnAgreement

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
