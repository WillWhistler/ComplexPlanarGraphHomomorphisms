module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotFoldProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayFold
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedList

/-!
# Source-paid inverse transcript for one column-clearing sweep

The source pivot row is retained once while each physical suffix
column emits the exact clearing scalar and two indices. Reversing
the framed output gives the order required for inverse replay.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

attribute [local irreducible] primePowerClearScalarProgram
  denseClearColumnAtProgram

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- One tagged inverse replay control. `false` records a forward
column shear with its scalar, source column, and target column. -/
abbrev DensePivotReplayEntry := Bool × ((ℕ × ℕ) × ℕ)

abbrev N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram := listBitEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev Row_finiteNetworkCyclicSmithDensePivotColumnReplayProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev Rows_finiteNetworkCyclicSmithDensePivotColumnReplayProgram := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
open FiniteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.RetainedEncoding := prodBitEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev ClientInputEncoding :=
  prodBitEncoding RetainedEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram) N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.TranscriptEncoding := listBitEncoding EntryEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotColumnReplayProgram.SourceEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram DenseEncoding

/-- Read the retained pivot and target coefficient, then print the
same scalar used by the matrix column-clearing step. -/
noncomputable def densePivotColumnReplayEntryProgram
    (p exponent : ℕ) :
    Program ((ℕ × List ℕ) × ℕ) DensePivotReplayEntry
      ClientInputEncoding EntryEncoding := by
  let retained : Program _ (ℕ × List ℕ)
      ClientInputEncoding RetainedEncoding :=
    projectFirst RetainedEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
  let source : Program _ ℕ ClientInputEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (projectFirst N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram).comp retained
  let coefficients : Program _ (List ℕ)
      ClientInputEncoding NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (projectSecond N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram).comp retained
  let target : Program _ ℕ ClientInputEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    projectSecond RetainedEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram
  let pivot : Program _ ℕ ClientInputEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram 0).comp
      (source.fanout coefficients)
  let entry : Program _ ℕ ClientInputEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (selectFramedListGetD N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram 0).comp
      (target.fanout coefficients)
  let scalar : Program _ ℕ ClientInputEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (primePowerClearScalarProgram p exponent).comp
      (pivot.fanout entry)
  let tagged : Program _ Bool ClientInputEncoding
      boolBitEncoding :=
    constant ClientInputEncoding boolBitEncoding false
  exact tagged.fanout ((scalar.fanout source).fanout target)

/-- On canonical physical row entries, the printed control is the
exact prime-power scalar for that target. -/
theorem densePivotColumnReplayEntryProgram_run
    (p exponent source target : ℕ) (coefficients : List ℕ)
    (hsource : source < coefficients.length)
    (htarget : target < coefficients.length)
    (hbound : ∀ coefficient ∈ coefficients,
      coefficient < p ^ exponent) :
    (densePivotColumnReplayEntryProgram p exponent).run
      ((source, coefficients), target) =
        (false, ((primePowerClearScalar p exponent
          coefficients[source] coefficients[target],
          source), target)) := by
  simp [densePivotColumnReplayEntryProgram,
    List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem htarget,
    primePowerClearScalarProgram_canonical p exponent
      coefficients[source] coefficients[target]
      (hbound _ (List.getElem_mem hsource))
      (hbound _ (List.getElem_mem htarget))]

/-- Print the inverse-order shear transcript from the retained
pivot row and source-paid physical suffix-column schedule. -/
noncomputable def densePivotColumnReplayProgram
    (p exponent : ℕ) :
    Program (ℕ × DenseSystemWord)
      (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding := by
  let source : Program _ ℕ SourceEncoding N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    projectFirst N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram DenseEncoding
  let system : Program _ DenseSystemWord
      SourceEncoding DenseEncoding :=
    projectSecond N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram DenseEncoding
  let rows : Program _ (List (List ℕ × ℕ))
      SourceEncoding Rows_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (projectSecond unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotColumnReplayProgram).comp system
  let width : Program _ ℕ SourceEncoding
      unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotColumnReplayProgram).comp system
  let pivotRow : Program _ (List ℕ × ℕ)
      SourceEncoding Row_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (selectFramedListGetD Row_finiteNetworkCyclicSmithDensePivotColumnReplayProgram ([], 0)).comp
      (source.fanout rows)
  let coefficients : Program _ (List ℕ)
      SourceEncoding NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    (projectFirst NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram N_finiteNetworkCyclicSmithDensePivotColumnReplayProgram).comp pivotRow
  let retained : Program _ (ℕ × List ℕ)
      SourceEncoding RetainedEncoding :=
    source.fanout coefficients
  let targets : Program _ (List ℕ)
      SourceEncoding NL_finiteNetworkCyclicSmithDensePivotColumnReplayProgram :=
    denseSuffixColumnTargetsProgram.comp
      (source.fanout width)
  let forward : Program _ (List DensePivotReplayEntry)
      SourceEncoding TranscriptEncoding :=
    (retainedWordRow
      (densePivotColumnReplayEntryProgram p exponent)).comp
        (retained.fanout targets)
  exact (reverseFramedList EntryEncoding).comp forward

/-- The printed list is the exact reverse of the successive
matrix-column operations, using each source pivot-row scalar. -/
theorem densePivotColumnReplayProgram_run
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    (densePivotColumnReplayProgram p exponent).run
      (start, system) =
      ((denseSuffixColumnTargetsProgram.run
        (start, system.1)).map fun target =>
          (false, (((denseClearColumnAt p exponent
            start target system).1, start), target))).reverse := by
  have hrowValid := hvalid.2 system.2[start]
    (List.getElem_mem hstartRow)
  have htarget (target : ℕ)
      (hmem : target ∈ denseSuffixColumnTargetsProgram.run
        (start, system.1)) :
      target < system.2[start].1.length := by
    rw [hrowValid.1]
    exact (denseSuffixColumnTargetsProgram_bounds start
      system.1 target hmem).2
  have hsource : start < system.2[start].1.length := by
    rw [hrowValid.1]
    exact hstartColumn
  simp only [densePivotColumnReplayProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    selectFramedListGetD_run, retainedWordRow_run,
    reverseFramedList_run]
  simp only [List.getElem?_eq_getElem hstartRow,
    Option.getD_some]
  congr 1
  apply List.map_congr_left
  intro target hmem
  rw [densePivotColumnReplayEntryProgram_run p exponent
    start target system.2[start].1 hsource (htarget target hmem)
    hrowValid.2.2]
  simp [denseClearColumnAt,
    List.getElem?_eq_getElem hstartRow,
    List.getElem?_eq_getElem hsource,
    List.getElem?_eq_getElem (htarget target hmem)]

/-- Every printed shear control has distinct in-range source and
target columns, as required by the inverse replay client. -/
theorem densePivotColumnReplayProgram_entries_valid
    (p exponent start : ℕ) (system : DenseSystemWord)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hstartRow : start < system.2.length)
    (hstartColumn : start < system.1) :
    ∀ entry ∈ (densePivotColumnReplayProgram p exponent).run
      (start, system),
        InverseColumnReplayEntryValid system.1 entry := by
  rw [densePivotColumnReplayProgram_run p exponent start
    system hvalid hstartRow hstartColumn]
  intro entry hentry
  simp only [List.mem_reverse] at hentry
  obtain ⟨target, htarget, rfl⟩ := List.mem_map.mp hentry
  have hbounds := denseSuffixColumnTargetsProgram_bounds
    start system.1 target htarget
  dsimp only [InverseColumnReplayEntryValid]
  exact ⟨hstartColumn, hbounds.2, by
    intro _
    omega⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
