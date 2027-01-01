module

public import SymPlGH.Complexity.Structured.NatFramedListSwap
public import SymPlGH.Complexity.Structured.RationalMatrixPivotTranscriptStepProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# One source-paid selected-row transcript update

The machine carries a physical list of original-row labels in current
physical-row order and a list of selected original rows. On a found
pivot it records the pre-swap source label and exchanges the two
physical labels. It leaves both lists unchanged on an inactive rank or
sentinel scan. Its relation to the mathematical pivot-minor history is
a separate bridge.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSelectedRowTranscriptStep.QL := listBitEncoding ratBitEncoding
open RationalSelectedRowTranscriptStep
abbrev RationalSelectedRowTranscriptStep.QLL := listBitEncoding QL
abbrev RationalSelectedRowTranscriptStep.N := natBitEncoding
abbrev RationalSelectedRowTranscriptStep.NL := listBitEncoding N
abbrev RationalSelectedRowTranscriptStep.GaussianState := prodBitEncoding N QLL
abbrev RationalSelectedRowTranscriptStep.RowState := prodBitEncoding NL NL
abbrev RationalSelectedRowTranscriptStep.State := prodBitEncoding GaussianState RowState
abbrev RationalSelectedRowTranscriptStep.Input := prodBitEncoding State N

/-- One physical selected-row update, with all scans and list edits
implemented by structured standard-TM2 programs. -/
noncomputable def rationalSelectedRowTranscriptStep :
    Program (((ℕ × List (List ℚ)) ×
      (List ℕ × List ℕ)) × ℕ)
      (List ℕ × List ℕ) Input RowState := by
  let state := projectFirst State N
  let column := projectSecond State N
  let gaussian := (projectFirst GaussianState RowState).comp state
  let rowState := (projectSecond GaussianState RowState).comp state
  let rank := (projectFirst N QLL).comp gaussian
  let rows := (projectSecond N QLL).comp gaussian
  let labels := (projectFirst NL NL).comp rowState
  let selected := (projectSecond NL NL).comp rowState
  let count := (lengthFramedList QL).comp rows
  let active := lessThan.comp (rank.fanout count)
  let pivot := rationalColumnPivotProgram.comp
    ((column.fanout rank).fanout rows)
  let found := lessThan.comp (pivot.fanout count)
  let chosen := (selectFramedListGetD N 0).comp
    (pivot.fanout labels)
  let swapped := swapNatFramedList.comp
    ((rank.fanout pivot).fanout labels)
  let appended := (appendSingletonFramedList N).comp
    (selected.fanout chosen)
  let updated := swapped.fanout appended
  let foundResult := (selectByBool RowState).comp
    (found.fanout (updated.fanout rowState))
  exact (selectByBool RowState).comp
    (active.fanout (foundResult.fanout rowState))

/-- On a found pivot, the step records the original label of the pivot row and updates the row
    labels by the pivot swap. -/
@[simp] theorem rationalSelectedRowTranscriptStep_run
    (rank column : ℕ) (rows : List (List ℚ))
    (labels selected : List ℕ) :
    rationalSelectedRowTranscriptStep.run
        (((rank, rows), (labels, selected)), column) =
      if rank < rows.length then
        let pivot := rationalColumnPivotProgram.run
          ((column, rank), rows)
        if pivot < rows.length then
          (swapNatFramedList.run ((rank, pivot), labels),
            selected ++ [labels[pivot]?.getD 0])
        else (labels, selected)
      else (labels, selected) := by
  simp [rationalSelectedRowTranscriptStep]

end SymPlGH.Complexity.Structured
