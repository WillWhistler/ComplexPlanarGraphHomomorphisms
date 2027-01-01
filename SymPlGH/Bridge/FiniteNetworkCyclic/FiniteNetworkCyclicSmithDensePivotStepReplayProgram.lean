module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotColumnScalarStable
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid inverse controls for one dense Smith pivot

On a selected pivot, the inverse transcript lists the column
clearing shears in reverse physical order, followed by the selected
column swap. An absent pivot prints the empty list.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDensePivotStepReplayProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotStepReplayProgram := listBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram
abbrev Row_finiteNetworkCyclicSmithDensePivotStepReplayProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram
abbrev Rows_finiteNetworkCyclicSmithDensePivotStepReplayProgram := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotStepReplayProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepReplayProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotStepReplayProgram
open FiniteNetworkCyclicSmithDensePivotStepReplayProgram
abbrev SelectionEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram))
abbrev FiniteNetworkCyclicSmithDensePivotStepReplayProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram) N_finiteNetworkCyclicSmithDensePivotStepReplayProgram
abbrev FiniteNetworkCyclicSmithDensePivotStepReplayProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDensePivotStepReplayProgram.TranscriptEncoding := listBitEncoding EntryEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotStepReplayProgram.SourceEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram DenseEncoding
noncomputable abbrev RelocatedEncoding :=
  prodBitEncoding SelectionEncoding DenseEncoding

/-- Print the selected pivot's inverse column operation list, with
the matching selected swap after all reversed shears. -/
noncomputable def densePivotStepReplayProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding := by
  let source : Program _ ℕ SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotStepReplayProgram DenseEncoding
  let relocated : Program _
      ((ℕ × (ℕ × (ℕ × ℕ))) × DenseSystemWord)
      SourceEncoding RelocatedEncoding :=
    densePivotRelocateProgram p exponent
  let selection : Program _ (ℕ × (ℕ × (ℕ × ℕ)))
      SourceEncoding SelectionEncoding :=
    (projectFirst SelectionEncoding DenseEncoding).comp relocated
  let changedSystem : Program _ DenseSystemWord
      SourceEncoding DenseEncoding :=
    (projectSecond SelectionEncoding DenseEncoding).comp relocated
  let valuation : Program _ ℕ SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram))).comp
      selection
  let selectedRow : Program _ (ℕ × (ℕ × ℕ))
      SourceEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram)) :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram))).comp
      selection
  let selectedColumnValue : Program _ (ℕ × ℕ)
      SourceEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram) :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotStepReplayProgram (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram)).comp selectedRow
  let selectedColumn : Program _ ℕ SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotStepReplayProgram N_finiteNetworkCyclicSmithDensePivotStepReplayProgram).comp selectedColumnValue
  let shearEntries : Program _ (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding :=
    (densePivotColumnReplayProgram p exponent).comp
      (source.fanout changedSystem)
  let tag : Program _ Bool SourceEncoding boolBitEncoding :=
    constant SourceEncoding boolBitEncoding true
  let zero : Program _ ℕ SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram :=
    constant SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram 0
  let swapEntry : Program _ DensePivotReplayEntry
      SourceEncoding EntryEncoding :=
    tag.fanout ((zero.fanout selectedColumn).fanout source)
  let swapList : Program _ (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding :=
    (singletonFramedList EntryEncoding).comp swapEntry
  let complete : Program _ (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding :=
    (appendFramedList EntryEncoding).comp
      (shearEntries.fanout swapList)
  let found : Program _ Bool SourceEncoding boolBitEncoding :=
    lessThan.comp (valuation.fanout
      (constant SourceEncoding N_finiteNetworkCyclicSmithDensePivotStepReplayProgram exponent))
  let empty : Program _ (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding :=
    constant SourceEncoding TranscriptEncoding []
  exact (selectByBool TranscriptEncoding).comp
    (found.fanout (complete.fanout empty))

/-- The exact per-pivot inverse transcript printed by the standard
machine, including its no-pivot empty branch. -/
theorem densePivotStepReplayProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord) :
    let relocated := (densePivotRelocateProgram p exponent).run
      (start, system)
    (densePivotStepReplayProgram p exponent).run
      (start, system) =
      if relocated.1.1 < exponent then
        (densePivotColumnReplayProgram p exponent).run
          (start, relocated.2) ++
            [(true, ((0, relocated.1.2.2.1), start))]
      else [] := by
  simp [densePivotStepReplayProgram]

/-- Relocating a selected pivot changes neither the declared width
nor the number of physical rows. -/
theorem densePivotRelocateProgram_success_shape
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent) :
    let relocated := (densePivotRelocateProgram p exponent).run
      (start, system)
    relocated.2.1 = system.1 ∧
      relocated.2.2.length = system.2.length := by
  change ((densePivotRelocateProgram p exponent).run
    (start, system)).2.1 = system.1 ∧
    ((densePivotRelocateProgram p exponent).run
      (start, system)).2.2.length = system.2.length
  rw [densePivotRelocate_success_system p exponent start
    system hfound]
  simp [denseSwapColumnSystem, denseSwapSystem]

/-- Every printed one-pivot replay control has physical in-range
columns; the absent-pivot branch has no controls. -/
theorem densePivotStepReplayProgram_entries_valid
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system) :
    ∀ entry ∈ (densePivotStepReplayProgram p exponent).run
      (start, system),
      InverseColumnReplayEntryValid system.1 entry := by
  let relocated := (densePivotRelocateProgram p exponent).run
    (start, system)
  have hselection : relocated.1 =
      (densePivotSelectProgram p exponent).run
        (start, system) := by
    change ((densePivotRelocateProgram p exponent).run
      (start, system)).1 = _
    rw [densePivotRelocateProgram_run]
    rfl
  rw [densePivotStepReplayProgram_run]
  by_cases hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent
  · rw [hselection, ite_eq_left hfound]
    have hshape := densePivotRelocateProgram_success_shape
      p exponent start system hfound
    dsimp only at hshape
    have hrelocatedValid := densePivotRelocateProgram_valid
      p exponent start system hvalid hfound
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
    have hstartRow : start < relocated.2.2.length := by
      rw [hshape.2]
      exact lt_of_le_of_lt hrowActive hrow
    have hstartColumn : start < relocated.2.1 := by
      rw [hshape.1]
      exact hstartWidth
    have hshears := densePivotColumnReplayProgram_entries_valid
      p exponent start relocated.2 hrelocatedValid
        hstartRow hstartColumn
    intro entry hmem
    rcases List.mem_append.mp hmem with hshear | hswap
    · have h := hshears entry hshear
      rw [hshape.1] at h
      exact h
    · have heq := List.mem_singleton.mp hswap
      subst entry
      have hselectedColumn : relocated.1.2.2.1 < system.1 := by
        rw [hselection, hentry]
        exact hcolumnWidth
      simpa [InverseColumnReplayEntryValid, hselection] using
        (show relocated.1.2.2.1 < system.1 ∧
          start < system.1 from ⟨hselectedColumn, hstartWidth⟩)
  · rw [hselection, ite_eq_right hfound]
    intro entry hmem
    cases hmem

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
