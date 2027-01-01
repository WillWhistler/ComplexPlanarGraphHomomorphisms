module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotTranscriptStepProgram
public import SymPlGH.Complexity.Structured.RationalSelectedRowTranscriptStep

/-!
# Physical Gaussian pivot transcripts on both axes

This source-paid structured step prints the chosen source columns,
the current physical original-row labels and the selected source
rows. The two component machines scan the same old Gaussian word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPairedPivotTranscriptStep.QL := listBitEncoding ratBitEncoding
open RationalPairedPivotTranscriptStep
abbrev RationalPairedPivotTranscriptStep.QLL := listBitEncoding QL
abbrev RationalPairedPivotTranscriptStep.N := natBitEncoding
abbrev RationalPairedPivotTranscriptStep.NL := listBitEncoding N
abbrev RationalPairedPivotTranscriptStep.Gaussian := prodBitEncoding N QLL
abbrev RationalPairedPivotTranscriptStep.ColumnState := prodBitEncoding Gaussian NL
abbrev RationalPairedPivotTranscriptStep.RowState := prodBitEncoding NL NL
abbrev RationalPairedPivotTranscriptStep.State := prodBitEncoding ColumnState RowState
abbrev RationalPairedPivotTranscriptStep.Input := prodBitEncoding State N

/-- One costed physical Gaussian step that carries printed pivot
columns, row labels and selected original rows. -/
noncomputable def rationalPairedPivotTranscriptStep
    (capConstant exponent : ℕ) :
    Program ((((ℕ × List (List ℚ)) × List ℕ) ×
      (List ℕ × List ℕ)) × ℕ)
      (((ℕ × List (List ℚ)) × List ℕ) ×
        (List ℕ × List ℕ)) Input State := by
  let state := projectFirst State N
  let column := projectSecond State N
  let columnState := (projectFirst ColumnState RowState).comp state
  let rowState := (projectSecond ColumnState RowState).comp state
  let gaussian := (projectFirst Gaussian NL).comp columnState
  let nextColumns := (rationalMatrixPivotTranscriptStepProgram
    capConstant exponent).comp (columnState.fanout column)
  let nextRows := rationalSelectedRowTranscriptStep.comp
    ((gaussian.fanout rowState).fanout column)
  exact nextColumns.fanout nextRows

/-- The paired step performs the pivot-column transcript step and the selected-row transcript step
    on the same state. -/
@[simp] theorem rationalPairedPivotTranscriptStep_run
    (capConstant exponent rank column : ℕ)
    (rows : List (List ℚ))
    (pivots labels selected : List ℕ) :
    (rationalPairedPivotTranscriptStep
      capConstant exponent).run
        ((((rank, rows), pivots), (labels, selected)), column) =
      ((rationalMatrixPivotTranscriptStepProgram
        capConstant exponent).run
          (((rank, rows), pivots), column),
       rationalSelectedRowTranscriptStep.run
          (((rank, rows), (labels, selected)), column)) := by
  simp [rationalPairedPivotTranscriptStep]

end SymPlGH.Complexity.Structured
