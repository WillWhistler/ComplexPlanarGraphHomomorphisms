module

public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceProgram
public import SymPlGH.Complexity.Structured.RationalColumnPivotNormalizeProgram

/-!
# Physical rational pivot-and-column program

One source-paid machine scans the selected column, swaps a found
pivot into the source position, normalizes it, then performs the
source-capped elimination of all later physical rows. It retains
the pivot index, including the row-count sentinel.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalMatrixPivotColumnProgram.QL := listBitEncoding ratBitEncoding
open RationalMatrixPivotColumnProgram
abbrev RationalMatrixPivotColumnProgram.QLL := listBitEncoding QL
abbrev RationalMatrixPivotColumnProgram.N := natBitEncoding
abbrev RationalMatrixPivotColumnProgram.Control := prodBitEncoding N N
abbrev RationalMatrixPivotColumnProgram.Input := prodBitEncoding Control QLL
abbrev RationalMatrixPivotColumnProgram.Output := prodBitEncoding N QLL

/-- The polynomial-time program sending `((column, start), rows)` to the pivot index found by
    normalizing column `column` from row `start`, paired with the rows after the suffix elimination
    of that column from `start` in the normalized rows. -/
noncomputable def rationalMatrixPivotColumnProgram
    (constant exponent : ℕ) :
    Program ((ℕ × ℕ) × List (List ℚ))
      (ℕ × List (List ℚ)) Input Output := by
  let control := projectFirst Control QLL
  let normalized := rationalColumnPivotNormalizeProgram
  let pivot := (projectFirst N QLL).comp normalized
  let normalizedRows := (projectSecond N QLL).comp normalized
  let state := control.fanout normalizedRows
  let eliminated :=
    (rationalMatrixSuffixEliminationFromSourceProgram
      constant exponent).comp state
  let eliminatedRows :=
    (projectSecond Control QLL).comp eliminated
  exact pivot.fanout eliminatedRows

/-- The program swaps a found pivot into the start row, normalizes it and eliminates the column
    below it. -/
@[simp] theorem rationalMatrixPivotColumnProgram_run
    (constant exponent column start : ℕ)
    (rows : List (List ℚ)) :
    (rationalMatrixPivotColumnProgram constant exponent).run
        ((column, start), rows) =
      let normalized := rationalColumnPivotNormalizeProgram.run
        ((column, start), rows)
      (normalized.1,
        ((rationalMatrixSuffixEliminationFromSourceProgram
          constant exponent).run
            ((column, start), normalized.2)).2) := by
  simp [rationalMatrixPivotColumnProgram]

end SymPlGH.Complexity.Structured
