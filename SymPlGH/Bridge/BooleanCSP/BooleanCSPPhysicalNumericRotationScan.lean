module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationValidity
public import SymPlGH.Complexity.Structured.FramedListEnumerateNested
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid physical variable-incidence scan

For each occurrence ID in each physical variable row, compare the row's
variable index with the source scope table at that ID. An absent ID is
rejected. This scan handles bounds and variable incidence; duplicate-free
and complete coverage require a separate check.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPhysicalNumericRotationScan := natBitEncoding
abbrev BooleanCSPPhysicalNumericRotationScan.NL := listBitEncoding N_booleanCSPPhysicalNumericRotationScan
open BooleanCSPPhysicalNumericRotationScan
abbrev BooleanCSPPhysicalNumericRotationScan.NLL := listBitEncoding NL
abbrev BooleanCSPPhysicalNumericRotationScan.Pair := prodBitEncoding N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan
abbrev BooleanCSPPhysicalNumericRotationScan.Pairs := listBitEncoding Pair
abbrev Input_booleanCSPPhysicalNumericRotationScan := prodBitEncoding NL Pairs
abbrev BooleanCSPPhysicalNumericRotationScan.Client := prodBitEncoding NL Pair

/-- One row-index/occurrence-ID pair for every physical variable-row
entry. The unused inner position is discarded after enumeration. -/
noncomputable def physicalRotationTaggedEntriesProgram :
    Program (List (List ℕ)) (List (ℕ × ℕ)) NLL Pairs := by
  let triple := prodBitEncoding N_booleanCSPPhysicalNumericRotationScan (prodBitEncoding N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan)
  let row : Program (ℕ × (ℕ × ℕ)) ℕ triple N_booleanCSPPhysicalNumericRotationScan :=
    projectFirst N_booleanCSPPhysicalNumericRotationScan (prodBitEncoding N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan)
  let entry : Program (ℕ × (ℕ × ℕ)) ℕ triple N_booleanCSPPhysicalNumericRotationScan :=
    (projectSecond N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan).comp
      (projectSecond N_booleanCSPPhysicalNumericRotationScan (prodBitEncoding N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan))
  exact (mapFramedList (row.fanout entry)).comp
    (enumerateNestedFramedList N_booleanCSPPhysicalNumericRotationScan)

/-- The tagged entries program returns, for each framed position of the rows, its row index paired
    with its entry. -/
@[simp] theorem physicalRotationTaggedEntriesProgram_run
    (rows : List (List ℕ)) :
    physicalRotationTaggedEntriesProgram.run rows =
      (nestedFramedPositions rows).map
        (fun triple => (triple.1, triple.2.2)) := by
  simp [physicalRotationTaggedEntriesProgram]

/-- Check one listed occurrence against the physical flattened source
scope table. The optional selector rejects out-of-range occurrence IDs. -/
noncomputable def physicalRotationIncidenceCellProgram :
    Program (List ℕ × (ℕ × ℕ)) Bool Client boolBitEncoding := by
  let source : Program _ (List ℕ) Client NL := projectFirst NL Pair
  let tagged : Program _ (ℕ × ℕ) Client Pair := projectSecond NL Pair
  let variableNumber : Program _ ℕ Client N_booleanCSPPhysicalNumericRotationScan := (projectFirst N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan).comp tagged
  let occurrence : Program _ ℕ Client N_booleanCSPPhysicalNumericRotationScan := (projectSecond N_booleanCSPPhysicalNumericRotationScan N_booleanCSPPhysicalNumericRotationScan).comp tagged
  let selected := (selectOptionalFramedList N_booleanCSPPhysicalNumericRotationScan).comp
    (occurrence.fanout source)
  let present := (optionIsSome N_booleanCSPPhysicalNumericRotationScan).comp selected
  let value := (optionGetD N_booleanCSPPhysicalNumericRotationScan 0).comp selected
  let sameVariable := equal.comp (variableNumber.fanout value)
  exact andBoolProgram.comp (present.fanout sameVariable)

/-- The incidence cell test checks that an occurrence belongs to the variable. -/
@[simp] theorem physicalRotationIncidenceCellProgram_run
    (source : List ℕ) (variableNumber occurrence : ℕ) :
    physicalRotationIncidenceCellProgram.run
        (source, (variableNumber, occurrence)) =
      decide (source[occurrence]? = some variableNumber) := by
  simp [physicalRotationIncidenceCellProgram]
  cases h : source[occurrence]? with
  | none => simp
  | some value => simp [eq_comm]

/-- A standard TM2 validates every physically listed incidence against
the actual source scope entries. -/
noncomputable def physicalRotationIncidenceScanProgram :
    Program (List ℕ × List (ℕ × ℕ)) Bool
      Input_booleanCSPPhysicalNumericRotationScan boolBitEncoding :=
  allBoolFramedListProgram.comp
    (retainedWordRow physicalRotationIncidenceCellProgram)

/-- The incidence scan succeeds exactly when every tagged occurrence belongs to its variable. -/
theorem physicalRotationIncidenceScanProgram_eq_true_iff
    (source : List ℕ) (tagged : List (ℕ × ℕ)) :
    physicalRotationIncidenceScanProgram.run (source, tagged) = true ↔
      ∀ pair ∈ tagged, source[pair.2]? = some pair.1 := by
  rw [physicalRotationIncidenceScanProgram]
  simp only [Program.comp_run, retainedWordRow_run]
  rw [allBoolFramedListProgram_eq_true_iff]
  constructor
  · intro h pair hmem
    have := h (physicalRotationIncidenceCellProgram.run (source, pair))
      (List.mem_map.mpr ⟨pair, hmem, rfl⟩)
    rcases pair with ⟨variableNumber, occurrence⟩
    simpa only [physicalRotationIncidenceCellProgram_run,
      decide_eq_true_eq] using this
  · intro h value hmem
    obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hmem
    rcases pair with ⟨variableNumber, occurrence⟩
    simpa only [physicalRotationIncidenceCellProgram_run,
      decide_eq_true_eq] using h (variableNumber, occurrence) hpair

abbrev BooleanCSPPhysicalNumericRotationScan.PhysicalSourceBits :=
  prodBitEncoding RawInstance.complexityBitEncoding NLL

/-- The complete source-paid incidence scan takes only the encoded numeric
CSP and its physical cyclic variable rows. -/
noncomputable def physicalRawRotationIncidenceProgram :
    Program (RawInstance × List (List ℕ)) Bool
      PhysicalSourceBits boolBitEncoding := by
  let code : Program _ RawInstance PhysicalSourceBits
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding NLL
  let rows : Program _ (List (List ℕ)) PhysicalSourceBits NLL :=
    projectSecond RawInstance.complexityBitEncoding NLL
  let source := RawInstance.scopeOccurrenceRowProgram.comp code
  let tagged := physicalRotationTaggedEntriesProgram.comp rows
  exact physicalRotationIncidenceScanProgram.comp (source.fanout tagged)

/-- The rotation incidence check succeeds exactly when the rows match the incidence of the
    instance. -/
theorem physicalRawRotationIncidenceProgram_eq_true_iff
    (code : RawInstance) (rows : List (List ℕ)) :
    physicalRawRotationIncidenceProgram.run (code, rows) = true ↔
      ∀ triple ∈ nestedFramedPositions rows,
        code.scopeOccurrenceRow[triple.2.2]? = some triple.1 := by
  rw [physicalRawRotationIncidenceProgram]
  simp only [Program.comp_run, Program.fanout_run,
    RawInstance.scopeOccurrenceRowProgram_run,
    physicalRotationTaggedEntriesProgram_run]
  rw [physicalRotationIncidenceScanProgram_eq_true_iff]
  constructor
  · intro h triple hmem
    exact h (triple.1, triple.2.2)
      (List.mem_map.mpr ⟨triple, hmem, rfl⟩)
  · intro h pair hmem
    obtain ⟨triple, htriple, hp⟩ := List.mem_map.mp hmem
    subst pair
    exact h triple htriple

end SymPlGH.Bridge
