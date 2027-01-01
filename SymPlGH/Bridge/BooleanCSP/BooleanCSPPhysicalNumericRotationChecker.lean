module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalNumericRotationCoverage
public import SymPlGH.Complexity.Structured.UnaryConversion

/-!
# Physical numeric CSP rotation checker

The checker combines the physical variable-row count, the scope-table
incidence scan, and unique coverage of every scope occurrence. It reads
only the numeric CSP and cyclic variable rows. Planarity is a separate
certificate on the induced map.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPhysicalNumericRotationChecker := natBitEncoding
abbrev BooleanCSPPhysicalNumericRotationChecker.NL := listBitEncoding N_booleanCSPPhysicalNumericRotationChecker
open BooleanCSPPhysicalNumericRotationChecker
abbrev BooleanCSPPhysicalNumericRotationChecker.NLL := listBitEncoding NL
abbrev Input_booleanCSPPhysicalNumericRotationChecker :=
  prodBitEncoding RawInstance.complexityBitEncoding NLL

/-- The declared variable count must equal the number of framed cyclic
rows, including empty rows for isolated variables. -/
noncomputable def physicalRawRotationRowCountProgram :
    Program (RawInstance × List (List ℕ)) Bool Input_booleanCSPPhysicalNumericRotationChecker boolBitEncoding := by
  let code : Program _ RawInstance Input_booleanCSPPhysicalNumericRotationChecker RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding NLL
  let rows : Program _ (List (List ℕ)) Input_booleanCSPPhysicalNumericRotationChecker NLL :=
    projectSecond RawInstance.complexityBitEncoding NLL
  let declared := unaryToBinary.comp
    (RawInstance.variableCountUnaryProgram.comp code)
  let actual := (lengthFramedList NL).comp rows
  exact equal.comp (declared.fanout actual)

/-- The row count check tests that there is one rotation row per variable. -/
@[simp] theorem physicalRawRotationRowCountProgram_run
    (code : RawInstance) (rows : List (List ℕ)) :
    physicalRawRotationRowCountProgram.run (code, rows) =
      decide (code.variableCount = rows.length) := by
  simp [physicalRawRotationRowCountProgram,
    lengthFramedList_run, equal_run]

/-- One standard TM2 checks all three physical incidence conditions. -/
noncomputable def physicalRawRotationValidityProgram :
    Program (RawInstance × List (List ℕ)) Bool Input_booleanCSPPhysicalNumericRotationChecker boolBitEncoding :=
  andBoolProgram.comp
    (physicalRawRotationRowCountProgram.fanout
      (andBoolProgram.comp
        (physicalRawRotationIncidenceProgram.fanout
          physicalRawRotationCoverageProgram)))

/-- The rotation checker accepts exactly when there is one row per variable, each row lists
    occurrences of its variable, and every scope occurrence is covered exactly once. -/
theorem physicalRawRotationValidityProgram_eq_true_iff
    (code : RawInstance) (rows : List (List ℕ)) :
    physicalRawRotationValidityProgram.run (code, rows) = true ↔
      rows.length = code.variableCount ∧
      (∀ triple ∈ nestedFramedPositions rows,
        code.scopeOccurrenceRow[triple.2.2]? = some triple.1) ∧
      (∀ id ∈ List.range code.scopeOccurrenceRow.length,
        (((nestedFramedPositions rows).map
          (fun triple => triple.2.2)).filter fun value => id = value).length = 1) := by
  simp only [physicalRawRotationValidityProgram,
    Program.comp_run, Program.fanout_run, andBoolProgram_run,
    Bool.and_eq_true,
    physicalRawRotationRowCountProgram_run,
    decide_eq_true_eq]
  rw [physicalRawRotationIncidenceProgram_eq_true_iff,
    physicalRawRotationCoverageProgram_eq_true_iff]
  simp [eq_comm]

end SymPlGH.Bridge
