module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotColumnStepProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# One rational Gaussian column step with a physical pivot-column transcript

The costed column step updates the rank and matrix. This wrapper
also retains a framed list of the columns on which that rank increased.
The attached list is an actual output word of the structured program.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixPivotTranscriptStepProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixPivotTranscriptStepProgram
abbrev RationalMatrixPivotTranscriptStepProgram.QLL := listBitEncoding QL
abbrev RationalMatrixPivotTranscriptStepProgram.N := natBitEncoding
abbrev RationalMatrixPivotTranscriptStepProgram.NL := listBitEncoding N
abbrev RationalMatrixPivotTranscriptStepProgram.GaussianState := prodBitEncoding N QLL
abbrev RationalMatrixPivotTranscriptStepProgram.TranscriptState := prodBitEncoding GaussianState NL
abbrev RationalMatrixPivotTranscriptStepProgram.Input := prodBitEncoding TranscriptState N

/-- Run one source-paid physical Gaussian column step and append the
processed column to the printed pivot list exactly when rank advances. -/
noncomputable def rationalMatrixPivotTranscriptStepProgram
    (capConstant exponent : ℕ) :
    Program (((ℕ × List (List ℚ)) × List ℕ) × ℕ)
      ((ℕ × List (List ℚ)) × List ℕ) Input TranscriptState := by
  let state := projectFirst TranscriptState N
  let column := projectSecond TranscriptState N
  let gaussian := (projectFirst GaussianState NL).comp state
  let pivots := (projectSecond GaussianState NL).comp state
  let next := (rationalMatrixPivotColumnStepProgram
    capConstant exponent).comp (gaussian.fanout column)
  let oldRank := (projectFirst N QLL).comp gaussian
  let newRank := (projectFirst N QLL).comp next
  let advanced := lessThan.comp (oldRank.fanout newRank)
  let appended := (appendSingletonFramedList N).comp
    (pivots.fanout column)
  let nextPivots := (selectByBool NL).comp
    (advanced.fanout (appended.fanout pivots))
  exact next.fanout nextPivots

/-- The transcript step performs a Gaussian column step and records the column when the rank
    increases. -/
@[simp] theorem rationalMatrixPivotTranscriptStepProgram_run
    (capConstant exponent rank column : ℕ)
    (rows : List (List ℚ)) (pivots : List ℕ) :
    (rationalMatrixPivotTranscriptStepProgram
      capConstant exponent).run (((rank, rows), pivots), column) =
      let next := (rationalMatrixPivotColumnStepProgram
        capConstant exponent).run ((rank, rows), column)
      (next, if rank < next.1 then pivots ++ [column] else pivots) := by
  simp [rationalMatrixPivotTranscriptStepProgram]

end SymPlGH.Complexity.Structured
