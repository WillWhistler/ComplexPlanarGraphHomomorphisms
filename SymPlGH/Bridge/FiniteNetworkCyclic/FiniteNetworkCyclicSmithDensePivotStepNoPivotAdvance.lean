module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotStepAdvance
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotSelectorExhaustive

/-!
# Zero-block branch of a dense Smith pivot step

An absent active pivot certifies that the entire active suffix is
zero. The source-paid step returns its original matrix and coset,
while the separated cut and diagonal prefix can advance.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- With a physical row and column at the current position, the
no-pivot branch advances both structural invariants without
changing either printed word. -/
theorem densePivotStepProgram_no_pivot_advance
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1)
    (hnone : ¬ ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hprefix : DenseDiagonalPrefix start system) :
    let result := (densePivotStepProgram p exponent).run
      (start, (system, coset))
    result.2 = (system, coset) ∧
      DenseProcessedBlockSeparated (start + 1) result.2.1 ∧
      DenseDiagonalPrefix (start + 1) result.2.1 := by
  have hzero : ∀ (row : ℕ) (hrow : row < system.2.length)
      (column : ℕ)
      (hcolumn : column < system.2[row].1.length),
      start ≤ row → start ≤ column →
        system.2[row].1[column] = 0 := by
    intro row hrow column hcolumn hrowActive hcolumnActive
    by_contra hnonzero
    exact hnone ((densePivotSelectProgram_found_iff
      p exponent start system hp hexponent hvalid).mpr
        ⟨row, hrow, column, hcolumn,
          hrowActive, hcolumnActive, hnonzero⟩)
  have hrowZero : ∀ column : ℕ,
      start < column → column < system.1 →
      ((system.2[start]?.getD ([], 0)).1[column]?.getD 0) = 0 := by
    intro column hactive hcolumn
    have hrowValid := hvalid.2 system.2[start]
      (List.getElem_mem hstartRow)
    have hphysical : column < system.2[start].1.length := by
      rw [hrowValid.1]
      exact hcolumn
    simpa [List.getElem?_eq_getElem hstartRow,
      List.getElem?_eq_getElem hphysical] using
      hzero start hstartRow column hphysical (le_refl _)
        (Nat.le_of_lt hactive)
  have hcolumnZero : ∀ row : ℕ,
      start < row → row < system.2.length →
      ((system.2[row]?.getD ([], 0)).1[start]?.getD 0) = 0 := by
    intro row hactive hrow
    have hrowValid := hvalid.2 system.2[row]
      (List.getElem_mem hrow)
    have hphysical : start < system.2[row].1.length := by
      rw [hrowValid.1]
      exact hstartColumn
    simpa [List.getElem?_eq_getElem hrow,
      List.getElem?_eq_getElem hphysical] using
      hzero row hrow start hphysical
        (Nat.le_of_lt hactive) (le_refl _)
  have hcut := denseProcessedBlockSeparated_succ
    start system hseparated hrowZero hcolumnZero
  have hnextPrefix := denseDiagonalPrefix_succ
    start system hprefix hseparated hrowZero
  have hsame := densePivotStepProgram_no_pivot
    p exponent start system coset hnone
  dsimp only
  rw [hsame]
  exact ⟨rfl, hcut, hnextPrefix⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
