module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveCompactCodeProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid isolated-vertex count

The complete incidence row pays for the declared vertex count, and
the active-origin row pays for the number retained by compaction.
Their difference is the exponent of the free-colour factor.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_graphMatrixActiveIsolateCountProgram := natBitEncoding
abbrev GraphMatrixActiveIsolateCountProgram.Flags :=
  prodBitEncoding boolBitEncoding boolBitEncoding
open GraphMatrixActiveIsolateCountProgram

/-- The number of declared isolates, printed from two physical row
lengths using binary truncated subtraction. -/
noncomputable def printedIsolateCountProgram :
    Program Code ℕ bitEncoding N_graphMatrixActiveIsolateCountProgram :=
  subtract.comp
    (((lengthFramedList Flags).comp incidenceRowsProgram).fanout
      ((lengthFramedList N_graphMatrixActiveIsolateCountProgram).comp printedActiveOriginsProgram))

/-- The isolate count program counts the isolated vertices. -/
@[simp] theorem printedIsolateCountProgram_run (source : Code) :
    printedIsolateCountProgram.run source =
      source.val.variableCount -
        (printedActiveVertices (edgesOfCode source)).length := by
  change (incidenceRowsProgram.run source).length -
    (printedActiveOriginsProgram.run source).length = _
  rw [incidenceRowsProgram_semantic,
    printedActiveOriginsProgram_semantic]
  simp

/-- The physical difference is the cardinality of the inactive
subtype used in the graph-value correction. -/
theorem printedIsolateCountProgram_eq_card (source : Code) :
    printedIsolateCountProgram.run source =
      Fintype.card
        {vertex : Fin source.val.variableCount //
          vertex ∉ activeVertices (edgesOfCode source)} := by
  rw [printedIsolateCountProgram_run,
    Fintype.card_subtype_compl
      (fun vertex : Fin source.val.variableCount =>
        vertex ∈ activeVertices (edgesOfCode source))]
  simp only [Fintype.card_fin]
  congr 1
  simpa using (Fintype.card_congr
    (printedActiveEquiv (edgesOfCode source))).symm

end SymPlGH.Problem.GraphMatrix
