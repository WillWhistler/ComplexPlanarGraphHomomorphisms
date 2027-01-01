module

public import SymPlGH.Bridge.PaletteActual.PaletteActualIdentificationScalar
public import SymPlGH.Bridge.DiagonalIdentificationFoldCorrect
public import SymPlGH.Bridge.DiagonalIdentificationSourcePaidFold
public import SymPlGH.Bridge.PermutationTableWordProgramCorrect
public import SymPlGH.Complexity.Structured.PermutationTableWordProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid route exponent from a numeric shrinking transcript

The numeric identification fold prints one route table per removed
coordinate and one terminal table. The total adjacent-word
machine accepts raw framed tables, including malformed ones. Mapping
it across the transcript and counting all printed adjacent letters
gives the exact exponent used in the fixed-resource scalar. The
typed-schedule comparison is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev PaletteActualIdentificationNumericRouteLength.N := natBitEncoding
open PaletteActualIdentificationNumericRouteLength
abbrev PaletteActualIdentificationNumericRouteLength.L := listBitEncoding N
abbrev PaletteActualIdentificationNumericRouteLength.LL := listBitEncoding L
abbrev PaletteActualIdentificationNumericRouteLength.Input := prodBitEncoding LL L

/-- A standard-TM2 route-word exponent compiler from the complete
raw numeric schedule transcript. Both the shrinking route rows and
the terminal relabelling row contribute adjacent crossings. -/
noncomputable def numericIdentificationRouteLengthProgram :
    Program (List (List ℕ) × List ℕ) ℕ
      Input unaryNatBitEncoding := by
  let steps : Program _ _ Input LL := projectFirst LL L
  let terminal : Program _ _ Input L := projectSecond LL L
  let stepWords :=
    (mapFramedList adjacentWordFromFramedTable).comp steps
  let terminalWord := adjacentWordFromFramedTable.comp terminal
  let allWords := (appendSingletonFramedList L).comp
    (stepWords.fanout terminalWord)
  exact (framedListLengthUnary N).comp
    ((flattenFramedList N).comp allWords)

/-- The route length program sums the lengths of the adjacent words of the steps and the terminal. -/
@[simp] theorem numericIdentificationRouteLengthProgram_run
    (steps : List (List ℕ)) (terminal : List ℕ) :
    numericIdentificationRouteLengthProgram.run
        (steps, terminal) =
      ((steps.map adjacentWordFromFramedTable.run) ++
        [adjacentWordFromFramedTable.run terminal]).flatten.length := by
  simp [numericIdentificationRouteLengthProgram]

private theorem adjacentWordFromFramedTable_range_empty
    (width : ℕ) :
    adjacentWordFromFramedTable.run (List.range width) = [] := by
  cases width with
  | zero =>
      simp [adjacentWordFromFramedTable_run,
        SymPlGH.Complexity.TM2ThreadedListFold.stateAfter]
  | succ n =>
      have hrange : List.range (n + 1) =
          naturalTable (fun index : Fin (n + 1) => index) := by
        unfold naturalTable
        rw [List.ofFn_eq_map, List.map_coe_finRange_eq_range]
      rw [hrange, adjacentWordFromFramedTable_correct]
      have haux : ∀ positions : List (Fin (n + 1)),
          adjacentWordAuxOfTable n positions
            (fun index => index) = [] := by
        intro positions
        induction positions with
        | nil => rfl
        | cons position rest ih =>
            simp [adjacentWordAuxOfTable, ih]
      simp [adjacentWordOfTable, haux]

/-- On a typed identification schedule, the total raw-table machine
counts exactly the adjacent-route exponent of its fixed-resource
scalar, including the terminal relabelling. -/
theorem numericIdentificationRouteLengthProgram_schedule
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target) :
    numericIdentificationRouteLengthProgram.run
        (schedule.stepRouteRows, schedule.terminalRow) =
      schedule.routeWordLength := by
  induction schedule with
  | done width =>
      simp only [numericIdentificationRouteLengthProgram_run,
        DiagonalIdentificationSchedule.stepRouteRows,
        DiagonalIdentificationSchedule.terminalRow,
        DiagonalIdentificationSchedule.routeWordLength,
        List.map_nil, List.nil_append, List.flatten_singleton,
        adjacentWordFromFramedTable_range_empty, List.length_nil]
  | relabel n permutation =>
      have hword := adjacentWordFromFramedTable_correct n permutation
      simpa [numericIdentificationRouteLengthProgram_run,
        DiagonalIdentificationSchedule.stepRouteRows,
        DiagonalIdentificationSchedule.terminalRow,
        DiagonalIdentificationSchedule.routeWordLength,
        naturalTable] using congrArg List.length hword
  | step permutation tail ih =>
      rename_i left target
      have hword := adjacentWordFromFramedTable_correct
        (left + 1) permutation
      simp only [numericIdentificationRouteLengthProgram_run,
        DiagonalIdentificationSchedule.stepRouteRows,
        DiagonalIdentificationSchedule.terminalRow,
        DiagonalIdentificationSchedule.routeWordLength,
        List.map_cons, List.cons_append, List.flatten_cons,
        List.length_append]
      rw [show List.ofFn (fun port : Fin (left + 2) =>
          (permutation port).val) = naturalTable permutation from rfl]
      rw [hword, List.length_map]
      exact congrArg
        (fun value => (adjacentWordOfTable (left + 1)
          permutation).length + value) ih

/-- From the bare public occurrence map and target width, run the
checked shrinking transcript writer and then count the exact route
word of each printed table. The source pays for both folds. -/
noncomputable def numericIdentificationSourcePaidRouteLengthProgram :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding N L) unaryNatBitEncoding := by
  let state := prodBitEncoding (prodBitEncoding N L) LL
  let source := numericIdentificationSourcePaidFoldProgram
  let routes : Program _ _ state LL :=
    projectSecond (prodBitEncoding N L) LL
  let terminal : Program _ _ state L :=
    (projectSecond N L).comp
      (projectFirst (prodBitEncoding N L) LL)
  exact numericIdentificationRouteLengthProgram.comp
    ((routes.fanout terminal).comp source)

/-- The route length program computes the length of the identification route. -/
@[simp] theorem numericIdentificationSourcePaidRouteLengthProgram_run
    (target : ℕ) (row : List ℕ) :
    numericIdentificationSourcePaidRouteLengthProgram.run
        (target, row) =
      let transcript := numericIdentificationSourcePaidFoldProgram.run
        (target, row)
      numericIdentificationRouteLengthProgram.run
        (transcript.2, transcript.1.2) := by
  rfl

end SymPlGH.Bridge
