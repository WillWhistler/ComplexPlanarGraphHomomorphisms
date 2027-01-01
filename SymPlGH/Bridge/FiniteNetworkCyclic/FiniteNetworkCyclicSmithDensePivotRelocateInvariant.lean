module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotRelocateCosetCorrect

/-!
# Processed-cut invariants under active pivot relocation

Swapping rows or columns inside the active suffix keeps every
previously processed cross-cut coefficient zero. The same coordinate
permutations preserve a common divisor on the active block.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.Structured

/-- A transposition of two active finite positions cannot cross
from the processed prefix into the active suffix. -/
theorem swapFin_activeCut
    {count start : ℕ} (first second index : Fin count)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val) :
    ((Equiv.swap first second index).val < start ↔
      index.val < start) := by
  by_cases hleft : index = first
  · subst index
    simp only [Equiv.swap_apply_left]
    omega
  · by_cases hright : index = second
    · subst index
      simp [Equiv.swap_apply_right]
      omega
    · have hswap : Equiv.swap first second index = index := by
        simp [Equiv.swap_apply_def, hleft, hright]
      rw [hswap]

/-- At each physical row position, the row swap reads the old row
at the matching finite transposition. -/
theorem denseSwapSystem_rowAt
    (system : DenseSystemWord)
    (first second : Fin system.2.length)
    (row : Fin system.2.length) :
    (denseSwapSystem first.val second.val system).2[row.val]?.getD
      ([], 0) = system.2[(Equiv.swap first second row).val] := by
  rw [denseSwapSystem]
  simp only [List.getElem?_mapIdx,
    List.getElem?_eq_getElem row.isLt]
  by_cases hfirst : row = first
  · subst row
    simp [Equiv.swap_apply_left]
  · by_cases hsecond : row = second
    · subst row
      have hne : second.val ≠ first.val := by
        intro heq
        exact hfirst (Fin.ext heq)
      simp [Equiv.swap_apply_right, hne]
    · have hfirstVal : row.val ≠ first.val := by
        intro heq
        exact hfirst (Fin.ext heq)
      have hsecondVal : row.val ≠ second.val := by
        intro heq
        exact hsecond (Fin.ext heq)
      simp [hfirstVal, hsecondVal, Equiv.swap_apply_def,
        hfirst, hsecond]

/-- Active row swaps preserve the processed-block separation. -/
theorem denseSwapSystem_separated
    (start : ℕ) (system : DenseSystemWord)
    (first second : Fin system.2.length)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hseparated : DenseProcessedBlockSeparated start system) :
    DenseProcessedBlockSeparated start
      (denseSwapSystem first.val second.val system) := by
  intro row hrow column hcolumn hcross
  have hrowInput : row < system.2.length := by
    simpa [denseSwapSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseSwapSystem] using hcolumn
  let rowIndex : Fin system.2.length := ⟨row, hrowInput⟩
  let oldIndex := Equiv.swap first second rowIndex
  have hrowEq := denseSwapSystem_rowAt system first second rowIndex
  have hcut := swapFin_activeCut first second rowIndex
    hfirst hsecond
  have hcutNatural : oldIndex.val < start ↔ row < start := by
    simpa [oldIndex, rowIndex] using hcut
  have hcrossOld :
      (oldIndex.val < start ∧ start ≤ column) ∨
        (start ≤ oldIndex.val ∧ column < start) := by
    rcases hcross with ⟨hbefore, hafter⟩ | ⟨hafter, hbefore⟩
    · exact Or.inl ⟨hcutNatural.mpr hbefore, hafter⟩
    · have hactiveOld : start ≤ oldIndex.val := by
        by_contra hnot
        have hbeforeOld : oldIndex.val < start := by omega
        have hbeforeNew := hcutNatural.mp hbeforeOld
        omega
      exact Or.inr ⟨hactiveOld, hbefore⟩
  rw [hrowEq]
  simpa [List.getElem?_eq_getElem oldIndex.isLt] using
    hseparated oldIndex.val oldIndex.isLt column
      hcolumnInput hcrossOld

/-- Active row swaps preserve a common divisor on every active
coefficient. -/
theorem denseSwapSystem_activeDivisible
    (divisor start : ℕ) (system : DenseSystemWord)
    (first second : Fin system.2.length)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hcommon : DenseActiveDivisible divisor start system) :
    DenseActiveDivisible divisor start
      (denseSwapSystem first.val second.val system) := by
  intro row hrow column hcolumn hrowActive hcolumnActive
  have hrowInput : row < system.2.length := by
    simpa [denseSwapSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseSwapSystem] using hcolumn
  let rowIndex : Fin system.2.length := ⟨row, hrowInput⟩
  let oldIndex := Equiv.swap first second rowIndex
  have hcut := swapFin_activeCut first second rowIndex
    hfirst hsecond
  have hcutNatural : oldIndex.val < start ↔ row < start := by
    simpa [oldIndex, rowIndex] using hcut
  have hrowOld : start ≤ oldIndex.val := by
    by_contra hnot
    have hbeforeOld : oldIndex.val < start := by omega
    have hbeforeNew := hcutNatural.mp hbeforeOld
    omega
  rw [denseSwapSystem_rowAt system first second rowIndex]
  simpa [List.getElem?_eq_getElem oldIndex.isLt] using
    hcommon oldIndex.val oldIndex.isLt column hcolumnInput
      hrowOld hcolumnActive

/-- The physical column swap reads the old coefficient at the
matching finite transposition in every canonical row. -/
theorem denseSwapColumnSystem_entry
    (system : DenseSystemWord)
    (first second : Fin system.1)
    (row : Fin system.2.length)
    (column : Fin system.1)
    (hwidth : system.2[row.val].1.length = system.1) :
    (((denseSwapColumnSystem first.val second.val system).2[row.val]?.getD
      ([], 0)).1[column.val]?.getD 0) =
      system.2[row.val].1[(Equiv.swap first second column).val] := by
  have hcoordinate := swapNatFramedList_coordinate
    system.2[row.val].1 system.1 hwidth first second column
  simpa [denseSwapColumnSystem, denseSwapColumnRow,
    List.getElem?_eq_getElem row.isLt,
    List.getElem?_eq_getElem
      (by rw [hwidth]; exact (Equiv.swap first second column).isLt)]
    using hcoordinate

/-- Active column swaps preserve the processed-block cut. -/
theorem denseSwapColumnSystem_separated
    (modulus start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (first second : Fin system.1)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hseparated : DenseProcessedBlockSeparated start system) :
    DenseProcessedBlockSeparated start
      (denseSwapColumnSystem first.val second.val system) := by
  intro row hrow column hcolumn hcross
  have hrowInput : row < system.2.length := by
    simpa [denseSwapColumnSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseSwapColumnSystem] using hcolumn
  let rowIndex : Fin system.2.length := ⟨row, hrowInput⟩
  let columnIndex : Fin system.1 := ⟨column, hcolumnInput⟩
  let oldColumn := Equiv.swap first second columnIndex
  have hrowWidth := (hvalid.2 system.2[row]
    (List.getElem_mem hrowInput)).1
  have holdPhysical : oldColumn.val < system.2[row].1.length := by
    rw [hrowWidth]
    exact oldColumn.isLt
  have hcut := swapFin_activeCut first second columnIndex
    hfirst hsecond
  have hcutNatural : oldColumn.val < start ↔ column < start := by
    simpa [oldColumn, columnIndex] using hcut
  have hcrossOld :
      (row < start ∧ start ≤ oldColumn.val) ∨
        (start ≤ row ∧ oldColumn.val < start) := by
    rcases hcross with ⟨hbefore, hafter⟩ | ⟨hafter, hbefore⟩
    · have hactiveOld : start ≤ oldColumn.val := by
        by_contra hnot
        have hbeforeOld : oldColumn.val < start := by omega
        have hbeforeNew := hcutNatural.mp hbeforeOld
        omega
      exact Or.inl ⟨hbefore, hactiveOld⟩
    · exact Or.inr ⟨hafter, hcutNatural.mpr hbefore⟩
  rw [denseSwapColumnSystem_entry system first second rowIndex
    columnIndex hrowWidth]
  simpa [List.getElem?_eq_getElem hrowInput,
    List.getElem?_eq_getElem holdPhysical] using
    hseparated row hrowInput oldColumn.val oldColumn.isLt
      hcrossOld

/-- Active column swaps preserve a common divisor on the active
matrix block. -/
theorem denseSwapColumnSystem_activeDivisible
    (modulus divisor start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid modulus system)
    (first second : Fin system.1)
    (hfirst : start ≤ first.val)
    (hsecond : start ≤ second.val)
    (hcommon : DenseActiveDivisible divisor start system) :
    DenseActiveDivisible divisor start
      (denseSwapColumnSystem first.val second.val system) := by
  intro row hrow column hcolumn hrowActive hcolumnActive
  have hrowInput : row < system.2.length := by
    simpa [denseSwapColumnSystem] using hrow
  have hcolumnInput : column < system.1 := by
    simpa [denseSwapColumnSystem] using hcolumn
  let rowIndex : Fin system.2.length := ⟨row, hrowInput⟩
  let columnIndex : Fin system.1 := ⟨column, hcolumnInput⟩
  let oldColumn := Equiv.swap first second columnIndex
  have hrowWidth := (hvalid.2 system.2[row]
    (List.getElem_mem hrowInput)).1
  have holdPhysical : oldColumn.val < system.2[row].1.length := by
    rw [hrowWidth]
    exact oldColumn.isLt
  have hcut := swapFin_activeCut first second columnIndex
    hfirst hsecond
  have hcutNatural : oldColumn.val < start ↔ column < start := by
    simpa [oldColumn, columnIndex] using hcut
  have hcolumnOld : start ≤ oldColumn.val := by
    by_contra hnot
    have hbeforeOld : oldColumn.val < start := by omega
    have hbeforeNew := hcutNatural.mp hbeforeOld
    omega
  rw [denseSwapColumnSystem_entry system first second rowIndex
    columnIndex hrowWidth]
  simpa [List.getElem?_eq_getElem hrowInput,
    List.getElem?_eq_getElem holdPhysical] using
    hcommon row hrowInput oldColumn.val oldColumn.isLt
      hrowActive hcolumnOld

/-- A strict minimum-valuation selection supplies a common numeric
prime-power divisor on the entire active matrix block. -/
theorem densePivotSelectProgram_activeDivisible
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hp : p.Prime)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    DenseActiveDivisible
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start system := by
  obtain ⟨selectedRow, hselectedRow, selectedColumn,
      hselectedColumn, _, _, _, _, _, hminimal⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  intro row hrow column hcolumn hrowActive hcolumnActive
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrow)
  have hphysical : column < system.2[row].1.length := by
    rw [hrowValid.1]
    exact hcolumn
  have hleast := hminimal row hrow column hphysical
    hrowActive hcolumnActive
  have hdiv := pow_truncatedPVal_dvd p exponent
    system.2[row].1[column] hp.ne_one
  have hpower := Nat.pow_dvd_pow p hleast
  simpa [List.getElem?_eq_getElem hrow,
    List.getElem?_eq_getElem hphysical] using
    dvd_trans hpower hdiv

/-- A successful paired relocation preserves the earlier cut and
puts the selected minimum-valuation divisor on its active block. -/
theorem densePivotRelocateCosetProgram_success_invariants
    (p exponent start : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent)
    (hseparated : DenseProcessedBlockSeparated start system) :
    let result := (densePivotRelocateCosetProgram p exponent).run
      (start, (system, coset))
    DenseProcessedBlockSeparated start result.2.1 ∧
      DenseActiveDivisible (p ^ result.1.1) start result.2.1 ∧
      result.2.1.2.length = system.2.length := by
  obtain ⟨row, hrow, column, hcolumn,
      hentry, hrowActive, hcolumnActive,
      _, _, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  have hstartRow : start < system.2.length :=
    lt_of_le_of_lt hrowActive hrow
  have hrowValid := hvalid.2 system.2[row]
    (List.getElem_mem hrow)
  have hcolumnWidth : column < system.1 := by
    rw [← hrowValid.1]
    exact hcolumn
  have hstartWidth : start < system.1 :=
    lt_of_le_of_lt hcolumnActive hcolumnWidth
  let rowIndex : Fin system.2.length := ⟨row, hrow⟩
  let startRowIndex : Fin system.2.length :=
    ⟨start, hstartRow⟩
  let columnIndex : Fin system.1 :=
    ⟨column, hcolumnWidth⟩
  let startColumnIndex : Fin system.1 :=
    ⟨start, hstartWidth⟩
  let rowSwapped := denseSwapSystem row start system
  have hrowValidNew : DenseSystemValid (p ^ exponent)
      rowSwapped := by
    simpa only [denseSwapSystemProgram_run] using
      (denseSwapSystemProgram_valid_iff (p ^ exponent)
        row start system hrow hstartRow).2 hvalid
  have hrowSeparated : DenseProcessedBlockSeparated start
      rowSwapped :=
    denseSwapSystem_separated start system rowIndex
      startRowIndex hrowActive (le_refl _) hseparated
  have hcommon := densePivotSelectProgram_activeDivisible
    p exponent start system hp hvalid hfound
  have hrowCommon : DenseActiveDivisible
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start rowSwapped :=
    denseSwapSystem_activeDivisible
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start system rowIndex
      startRowIndex hrowActive (le_refl _) hcommon
  have hcolumnSeparated : DenseProcessedBlockSeparated start
      (denseSwapColumnSystem column start rowSwapped) :=
    denseSwapColumnSystem_separated (p ^ exponent) start
      rowSwapped hrowValidNew columnIndex startColumnIndex
        hcolumnActive (le_refl _) hrowSeparated
  have hcolumnCommon : DenseActiveDivisible
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start
      (denseSwapColumnSystem column start rowSwapped) :=
    denseSwapColumnSystem_activeDivisible (p ^ exponent)
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start rowSwapped hrowValidNew
          columnIndex startColumnIndex hcolumnActive
            (le_refl _) hrowCommon
  rw [densePivotRelocateCosetProgram_run]
  unfold densePivotRelocateCoset
  change DenseProcessedBlockSeparated start
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 ∧
    DenseActiveDivisible
      (p ^ ((densePivotSelectProgram p exponent).run
        (start, system)).1) start
        ((densePivotRelocateProgram p exponent).run
          (start, system)).2 ∧
    ((densePivotRelocateProgram p exponent).run
      (start, system)).2.2.length = system.2.length
  rw [densePivotRelocate_success_system p exponent start
    system hfound, hentry]
  exact ⟨hcolumnSeparated, hcolumnCommon,
    by simp [denseSwapColumnSystem, denseSwapSystem]⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
