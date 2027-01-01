module

public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptCanonicalSource
public import SymPlGH.Complexity.Structured.RationalSelectedSubmatrixProgram

/-!
# Selected coefficient rows from the paired Gaussian transcript

The paired pivot transcript names original source rows and selected
coefficient columns. This standard TM2 gathers those source rows at
every physically supplied coefficient column. The output retains the
selected-column list needed by the kernel-projection printer.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalPairedPivotSelectedCoefficientRowsProgram.QL := listBitEncoding ratBitEncoding
open RationalPairedPivotSelectedCoefficientRowsProgram
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.QLL := listBitEncoding QL
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.N := natBitEncoding
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.NL := listBitEncoding N
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.Gaussian := prodBitEncoding N QLL
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.ColumnState := prodBitEncoding Gaussian NL
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.RowState := prodBitEncoding NL NL
private abbrev State := prodBitEncoding ColumnState RowState
abbrev RationalPairedPivotSelectedCoefficientRowsProgram.Input := prodBitEncoding QLL NL

/-- Print the selected original coefficient rows and selected
coefficient-column indices, both driven by the physical pivot
transcript. -/
noncomputable def rationalPairedPivotSelectedCoefficientRowsProgram :
    (stepConstant stepExponent : ℕ) →
    Program (List (List ℚ) × List ℕ)
      (List (List ℚ) × List ℕ)
      Input Input := fun stepConstant stepExponent => by
  let source := projectFirst QLL NL
  let schedule := projectSecond QLL NL
  let paired := rationalPairedPivotCanonicalSourceFold
    131088 4 stepConstant stepExponent
  let chosenRows :=
    ((projectSecond NL NL).comp
      (projectSecond ColumnState RowState)).comp paired
  let chosenColumns :=
    ((projectSecond Gaussian NL).comp
      (projectFirst ColumnState RowState)).comp paired
  let fullRows := rationalSelectedSubmatrixProgram.comp
    ((source.fanout chosenRows).fanout schedule)
  exact fullRows.fanout chosenColumns

/-- The program gathers the source rows named by the paired pivot transcript, restricted to the
    selected coefficient columns. -/
@[simp] theorem rationalPairedPivotSelectedCoefficientRowsProgram_run
    (stepConstant stepExponent : ℕ)
    (source : List (List ℚ)) (schedule : List ℕ) :
    let output :=
      (rationalPairedPivotCanonicalSourceFold
        131088 4 stepConstant stepExponent).run (source, schedule)
    (rationalPairedPivotSelectedCoefficientRowsProgram
        stepConstant stepExponent).run
        (source, schedule) =
      (rationalSelectedSubmatrixProgram.run
        ((source, output.2.2), schedule), output.1.2) := by
  simp [rationalPairedPivotSelectedCoefficientRowsProgram]

end SymPlGH.Complexity.Structured
