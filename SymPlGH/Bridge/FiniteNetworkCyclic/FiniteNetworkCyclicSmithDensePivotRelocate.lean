module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseColumnSwapSolution

/-!
# Source-paid relocation of a minimum-valuation dense pivot

The selector supplies physical row and column indices. A successful
search swaps that row and column into the source-encoded active start.
The full source word pays for selection and both complete matrix
rewrites. A failed search returns the input system literally.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotRelocate := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotRelocate := listBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocate
abbrev Row_finiteNetworkCyclicSmithDensePivotRelocate := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate
abbrev Rows_finiteNetworkCyclicSmithDensePivotRelocate := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotRelocate
abbrev FiniteNetworkCyclicSmithDensePivotRelocate.Position := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate
open FiniteNetworkCyclicSmithDensePivotRelocate
abbrev FiniteNetworkCyclicSmithDensePivotRelocate.Triple := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocate Position
abbrev FiniteNetworkCyclicSmithDensePivotRelocate.Selection := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocate Triple
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotRelocate.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotRelocate
noncomputable abbrev Input_finiteNetworkCyclicSmithDensePivotRelocate :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotRelocate DenseEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotRelocate.Output :=
  prodBitEncoding Selection DenseEncoding

/-- Semantic output of the source-paid relocation program. -/
noncomputable def densePivotRelocate
    (p exponent start : ℕ)
    (system : DenseSystemWord) :
    (ℕ × (ℕ × (ℕ × ℕ))) × DenseSystemWord :=
  let selection := (densePivotSelectProgram p exponent).run
    (start, system)
  (selection,
    if selection.1 < exponent then
      denseSwapColumnSystem selection.2.2.1 start
        (denseSwapSystem selection.2.1 start system)
    else system)

/-- Standard TM2 for the selected row swap followed by the selected
column swap, with an exact unsuccessful-search identity branch. -/
noncomputable def densePivotRelocateProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      ((ℕ × (ℕ × (ℕ × ℕ))) × DenseSystemWord)
      Input_finiteNetworkCyclicSmithDensePivotRelocate Output := by
  let start : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotRelocate DenseEncoding
  let system : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocate DenseEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDensePivotRelocate DenseEncoding
  let selection : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      Input_finiteNetworkCyclicSmithDensePivotRelocate Selection :=
    densePivotSelectProgram p exponent
  let valuation : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotRelocate Triple).comp selection
  let position : Program _ (ℕ × (ℕ × ℕ)) Input_finiteNetworkCyclicSmithDensePivotRelocate Triple :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotRelocate Triple).comp selection
  let row : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotRelocate Position).comp position
  let columnValue : Program _ (ℕ × ℕ) Input_finiteNetworkCyclicSmithDensePivotRelocate Position :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotRelocate Position).comp position
  let column : Program _ ℕ Input_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate).comp columnValue
  let rowSwapped : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocate
      DenseEncoding :=
    denseSwapSystemProgram.comp
      ((row.fanout start).fanout system)
  let columnSwapped : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocate
      DenseEncoding :=
    denseSwapColumnSystemProgram.comp
      ((column.fanout start).fanout rowSwapped)
  let found : Program _ Bool Input_finiteNetworkCyclicSmithDensePivotRelocate boolBitEncoding :=
    lessThan.comp
      (valuation.fanout (constant Input_finiteNetworkCyclicSmithDensePivotRelocate N_finiteNetworkCyclicSmithDensePivotRelocate exponent))
  let changed : Program _ DenseSystemWord Input_finiteNetworkCyclicSmithDensePivotRelocate DenseEncoding :=
    (selectByBool DenseEncoding).comp
      (found.fanout (columnSwapped.fanout system))
  exact selection.fanout changed

/-- The relocation program computes the relocation of the minimum-valuation pivot. -/
@[simp] theorem densePivotRelocateProgram_run
    (p exponent start : ℕ)
    (system : DenseSystemWord) :
    (densePivotRelocateProgram p exponent).run
        (start, system) =
      densePivotRelocate p exponent start system := by
  simp [densePivotRelocateProgram, densePivotRelocate]

/-- On the strict-minimum branch, the output is precisely the two
selected physical swaps. -/
theorem densePivotRelocate_success_system
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let selection := (densePivotSelectProgram p exponent).run
      (start, system)
    ((densePivotRelocateProgram p exponent).run
      (start, system)).2 =
      denseSwapColumnSystem selection.2.2.1 start
        (denseSwapSystem selection.2.1 start system) := by
  rw [densePivotRelocateProgram_run]
  change (if ((densePivotSelectProgram p exponent).run
    (start, system)).1 < exponent then _ else system) = _
  rw [ite_eq_left hfound]

/-- The selected source row occupies the active row position after
the row swap, including when both positions coincide. -/
theorem denseSwapSystem_at_target
    (source target : ℕ) (system : DenseSystemWord)
    (hsource : source < system.2.length)
    (htarget : target < system.2.length) :
    (denseSwapSystem source target system).2[target]?.getD
      ([], 0) = system.2[source] := by
  rw [denseSwapSystem]
  simp only [List.getElem?_mapIdx]
  rw [List.getElem?_eq_getElem htarget]
  by_cases hsame : target = source
  · subst source
    simp
  · simp [hsame, List.getElem?_eq_getElem hsource]

/-- The selected source coefficient occupies the active column
position after the column swap. -/
theorem denseSwapColumnRow_at_target
    (source target : ℕ) (row : List ℕ × ℕ)
    (hsource : source < row.1.length)
    (htarget : target < row.1.length) :
    (denseSwapColumnRow source target row).1[target]?.getD 0 =
      row.1[source] := by
  let first : Fin row.1.length := ⟨source, hsource⟩
  let second : Fin row.1.length := ⟨target, htarget⟩
  have hcoord := swapNatFramedList_coordinate row.1
    row.1.length rfl first second second
  simpa [denseSwapColumnRow, first, second,
    Equiv.swap_apply_right,
    List.getElem?_eq_getElem hsource] using hcoord

/-- The two physical swaps place a named coefficient at the
requested active diagonal position. -/
theorem denseSwapRowsColumns_pivot
    (row column start : ℕ)
    (system : DenseSystemWord)
    (hrow : row < system.2.length)
    (hstartRow : start < system.2.length)
    (hcolumn : column < system.2[row].1.length)
    (hstartColumn : start < system.2[row].1.length) :
    ((denseSwapColumnSystem column start
        (denseSwapSystem row start system)).2[start]?.getD
          ([], 0)).1[start]?.getD 0 =
      system.2[row].1[column] := by
  have hrowSwap := denseSwapSystem_at_target row start system
    hrow hstartRow
  have hstartMapped : start <
      (denseSwapSystem row start system).2.length := by
    simpa [denseSwapSystem] using hstartRow
  rw [denseSwapColumnSystem]
  rw [List.getElem?_map]
  rw [List.getElem?_eq_getElem hstartMapped]
  simp only [Option.map_some, Option.getD_some]
  have hrowSwap' :
      (denseSwapSystem row start system).2[start] =
        system.2[row] := by
    simpa [List.getElem?_eq_getElem hstartMapped] using hrowSwap
  rw [hrowSwap']
  exact denseSwapColumnRow_at_target column start
    system.2[row] hcolumn hstartColumn

/-- A successful source-paid relocation puts the selected nonzero
coefficient at the active diagonal position. -/
theorem densePivotRelocateProgram_pivot
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let result := (densePivotRelocateProgram p exponent).run
      (start, system)
    ((result.2.2[start]?.getD ([], 0)).1[start]?.getD 0) =
        result.1.2.2.2 ∧
      result.1.2.2.2 ≠ 0 := by
  let selection := (densePivotSelectProgram p exponent).run
    (start, system)
  obtain ⟨row, hrow, column, hcolumn,
      hentry, hrowActive, hcolumnActive,
      hnonzero, _, _⟩ :=
    densePivotSelectProgram_minimal p exponent start
      system hvalid hfound
  have hstartRow : start < system.2.length :=
    lt_of_le_of_lt hrowActive hrow
  have hstartColumn : start < system.2[row].1.length :=
    lt_of_le_of_lt hcolumnActive hcolumn
  have houtput :
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 =
      denseSwapColumnSystem column start
        (denseSwapSystem row start system) := by
    rw [densePivotRelocateProgram_run]
    change (if selection.1 < exponent then
      denseSwapColumnSystem selection.2.2.1 start
        (denseSwapSystem selection.2.1 start system)
      else system) = _
    rw [ite_eq_left hfound, hentry]
  have hplacement := denseSwapRowsColumns_pivot
    row column start system hrow hstartRow
      hcolumn hstartColumn
  have hchosen : ((densePivotRelocateProgram p exponent).run
      (start, system)).1.2.2.2 =
        system.2[row].1[column] := by
    rw [densePivotRelocateProgram_run]
    change selection.2.2.2 = _
    rw [hentry]
  refine ⟨?_, ?_⟩
  · rw [houtput]
    rw [hplacement]
    exact hchosen.symm
  · exact hchosen ▸ hnonzero

/-- Both selected swaps preserve the fixed-width canonical matrix
invariant on the successful prime-power branch. -/
theorem densePivotRelocateProgram_valid
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    DenseSystemValid (p ^ exponent)
      ((densePivotRelocateProgram p exponent).run
        (start, system)).2 := by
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
  have hrowSwappedValid : DenseSystemValid (p ^ exponent)
      (denseSwapSystem row start system) := by
    simpa only [denseSwapSystemProgram_run] using
      (denseSwapSystemProgram_valid_iff
        (p ^ exponent) row start system hrow hstartRow).2
          hvalid
  have hcolSwappedValid := denseSwapColumnSystem_valid
    (p ^ exponent) column start
      (denseSwapSystem row start system)
      hrowSwappedValid hcolumnWidth hstartWidth
  rw [densePivotRelocate_success_system p exponent start
    system hfound]
  rw [hentry]
  exact hcolSwappedValid

/-- On the successful branch, relocation preserves the entire dense
solution set after the matching numeric variable-label swap. -/
theorem densePivotRelocateProgram_solution_iff
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent)
    (labels : List ℕ)
    (hlabels : labels.length = system.1)
    (hbound : ∀ label ∈ labels,
      label < p ^ exponent) :
    let selection := (densePivotSelectProgram p exponent).run
      (start, system)
    DenseSystemSolution (p ^ exponent)
        ((densePivotRelocateProgram p exponent).run
          (start, system)).2 labels ↔
      DenseSystemSolution (p ^ exponent) system
        (swapNatFramedList.run
          ((selection.2.2.1, start), labels)) := by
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
  have hrowSwappedValid : DenseSystemValid (p ^ exponent)
      (denseSwapSystem row start system) := by
    simpa only [denseSwapSystemProgram_run] using
      (denseSwapSystemProgram_valid_iff
        (p ^ exponent) row start system hrow hstartRow).2
          hvalid
  rw [densePivotRelocate_success_system p exponent start
    system hfound]
  rw [hentry]
  have hcolumnIff :
      DenseSystemSolution (p ^ exponent)
          (denseSwapColumnSystem column start
            (denseSwapSystem row start system)) labels ↔
        DenseSystemSolution (p ^ exponent)
          (denseSwapSystem row start system)
          (swapNatFramedList.run
            ((column, start), labels)) := by
    simpa only [denseSwapColumnSystemProgram_run] using
      denseSwapColumnSystemProgram_solution_iff
        (p ^ exponent) (denseSwapSystem row start system)
        hrowSwappedValid
        ⟨column, hcolumnWidth⟩ ⟨start, hstartWidth⟩
        labels hlabels hbound
  have hrowIff :
      DenseSystemSolution (p ^ exponent)
          (denseSwapSystem row start system)
          (swapNatFramedList.run
            ((column, start), labels)) ↔
        DenseSystemSolution (p ^ exponent) system
          (swapNatFramedList.run
            ((column, start), labels)) := by
    simpa only [denseSwapSystemProgram_run] using
      denseSwapSystemProgram_solution_iff (p ^ exponent)
        row start system
        (swapNatFramedList.run ((column, start), labels))
        hrow hstartRow
  simpa only [hentry] using hcolumnIff.trans hrowIff

/-- Without an active pivot the relocation leaves the system unchanged. -/
@[simp] theorem densePivotRelocate_no_pivot
    (p exponent start : ℕ)
    (system : DenseSystemWord)
    (hnone : ((densePivotSelectProgram p exponent).run
      (start, system)).1 = exponent) :
    ((densePivotRelocateProgram p exponent).run
      (start, system)).2 = system := by
  rw [densePivotRelocateProgram_run]
  change (if ((densePivotSelectProgram p exponent).run
    (start, system)).1 < exponent then _ else system) = system
  rw [hnone]
  simp

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
