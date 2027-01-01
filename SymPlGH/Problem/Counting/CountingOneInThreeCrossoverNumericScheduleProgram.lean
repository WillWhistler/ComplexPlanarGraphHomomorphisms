module

public import SymPlGH.Problem.Counting.CountingOneInThreeCrossoverNumericFlexibleSpliceProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Costed schedule of physical crossover table splices

Every schedule entry contains a chosen first cell corner, two old
occurrence darts and two stage-specific rotation predecessors. The
literal standard-TM2 fold carries the complete rotation/pairing
tables. A physically supplied unary cap gives an unconditional
polynomial-time machine; exact ordinary fold semantics requires its
stated prefix-size certificate. Geometry must separately justify each
stage's face corridors and map interpretation.
-/

@[expose] public section

namespace SymPlGH.Problem.Potts.CrossoverNumericScheduleProgram

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_countingOneInThreeCrossoverNumericScheduleProgram := natBitEncoding
abbrev Row_countingOneInThreeCrossoverNumericScheduleProgram := listBitEncoding N_countingOneInThreeCrossoverNumericScheduleProgram
abbrev Rows_countingOneInThreeCrossoverNumericScheduleProgram := prodBitEncoding Row_countingOneInThreeCrossoverNumericScheduleProgram Row_countingOneInThreeCrossoverNumericScheduleProgram
abbrev Pair_countingOneInThreeCrossoverNumericScheduleProgram := prodBitEncoding N_countingOneInThreeCrossoverNumericScheduleProgram N_countingOneInThreeCrossoverNumericScheduleProgram
abbrev Sites_countingOneInThreeCrossoverNumericScheduleProgram := prodBitEncoding Pair_countingOneInThreeCrossoverNumericScheduleProgram Pair_countingOneInThreeCrossoverNumericScheduleProgram
abbrev CountingOneInThreeCrossoverNumericScheduleProgram.Entry := prodBitEncoding N_countingOneInThreeCrossoverNumericScheduleProgram Sites_countingOneInThreeCrossoverNumericScheduleProgram
open CountingOneInThreeCrossoverNumericScheduleProgram
abbrev CountingOneInThreeCrossoverNumericScheduleProgram.StepInput := prodBitEncoding Rows_countingOneInThreeCrossoverNumericScheduleProgram Entry

noncomputable def CountingOneInThreeCrossoverNumericScheduleProgram.tables :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (List ℕ × List ℕ) StepInput Rows_countingOneInThreeCrossoverNumericScheduleProgram :=
  projectFirst Rows_countingOneInThreeCrossoverNumericScheduleProgram Entry

noncomputable def CountingOneInThreeCrossoverNumericScheduleProgram.entry :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) StepInput Entry :=
  projectSecond Rows_countingOneInThreeCrossoverNumericScheduleProgram Entry

noncomputable def CountingOneInThreeCrossoverNumericScheduleProgram.firstCorner :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      ℕ StepInput N_countingOneInThreeCrossoverNumericScheduleProgram :=
  (projectFirst N_countingOneInThreeCrossoverNumericScheduleProgram Sites_countingOneInThreeCrossoverNumericScheduleProgram).comp entry

noncomputable def siteIndices :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      ((ℕ × ℕ) × (ℕ × ℕ)) StepInput Sites_countingOneInThreeCrossoverNumericScheduleProgram :=
  (projectSecond N_countingOneInThreeCrossoverNumericScheduleProgram Sites_countingOneInThreeCrossoverNumericScheduleProgram).comp entry

/-- One physical source-paid table update, with no first-corner
specialization. -/
noncomputable def step :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (List ℕ × List ℕ) StepInput Rows_countingOneInThreeCrossoverNumericScheduleProgram :=
  crossoverSpliceTablesAtInputX.comp
    (firstCorner.fanout (siteIndices.fanout tables))

/-- One schedule step splices a crossover table into the numeric tables. -/
@[simp] theorem step_run
    (oldTables : List ℕ × List ℕ)
    (corner x y predecessorX predecessorY : ℕ) :
    step.run
      (oldTables, (corner, ((x, y),
        (predecessorX, predecessorY)))) =
    crossoverSpliceNumericTablesAtInputX corner
      x y predecessorX predecessorY oldTables := by
  rfl

private noncomputable abbrev State :=
  cappedThreadStateEncoding Rows_countingOneInThreeCrossoverNumericScheduleProgram

end SymPlGH.Problem.Potts.CrossoverNumericScheduleProgram
