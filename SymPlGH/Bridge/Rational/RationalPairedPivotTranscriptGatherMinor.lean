module

public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptHistoryFold
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptCanonicalSource
public import SymPlGH.Complexity.Structured.RationalSelectedSubmatrixProgram

/-!
# Gather the selected minor printed by the paired Gaussian machine

The source matrix is retained alongside the capped paired output.
Its physically printed original-row and coefficient-column lists
feed the source-paid framed submatrix gatherer. The resulting word
is a square source minor whenever the paired output is exact.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev QL_rationalPairedPivotTranscriptGatherMinor := listBitEncoding ratBitEncoding
abbrev QLL_rationalPairedPivotTranscriptGatherMinor := listBitEncoding QL_rationalPairedPivotTranscriptGatherMinor
abbrev N_rationalPairedPivotTranscriptGatherMinor := natBitEncoding
abbrev NL_rationalPairedPivotTranscriptGatherMinor := listBitEncoding N_rationalPairedPivotTranscriptGatherMinor
abbrev Gaussian_rationalPairedPivotTranscriptGatherMinor := prodBitEncoding N_rationalPairedPivotTranscriptGatherMinor QLL_rationalPairedPivotTranscriptGatherMinor
abbrev ColumnState_rationalPairedPivotTranscriptGatherMinor := prodBitEncoding Gaussian_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor
abbrev RowState_rationalPairedPivotTranscriptGatherMinor := prodBitEncoding NL_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor
private abbrev State := prodBitEncoding ColumnState_rationalPairedPivotTranscriptGatherMinor RowState_rationalPairedPivotTranscriptGatherMinor
abbrev Input_rationalPairedPivotTranscriptGatherMinor := prodBitEncoding QLL_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor

/-- A standard TM2 gathers the square candidate named by the
canonical paired transcript from its original physical source rows. -/
noncomputable def rationalPairedPivotGatherMinorProgram :
    Program (List (List ℚ) × List ℕ) (List (List ℚ))
      Input_rationalPairedPivotTranscriptGatherMinor QLL_rationalPairedPivotTranscriptGatherMinor := by
  let paired := rationalPairedPivotCanonicalSourceFold
    131088 4
    rationalHistoryColumnCapConstant
    rationalHistoryColumnCapExponent
  let rows := projectFirst QLL_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor
  let selectedRows :=
    ((projectSecond NL_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor).comp
      (projectSecond ColumnState_rationalPairedPivotTranscriptGatherMinor RowState_rationalPairedPivotTranscriptGatherMinor)).comp paired
  let selectedColumns :=
    ((projectSecond Gaussian_rationalPairedPivotTranscriptGatherMinor NL_rationalPairedPivotTranscriptGatherMinor).comp
      (projectFirst ColumnState_rationalPairedPivotTranscriptGatherMinor RowState_rationalPairedPivotTranscriptGatherMinor)).comp paired
  exact rationalSelectedSubmatrixProgram.comp
    ((rows.fanout selectedRows).fanout selectedColumns)

/-- The gather minor program selects the pivot minor. -/
@[simp] theorem rationalPairedPivotGatherMinorProgram_run
    (rows : List (List ℚ)) (columns : List ℕ) :
    let output :=
      (rationalPairedPivotCanonicalSourceFold
        131088 4
        rationalHistoryColumnCapConstant
        rationalHistoryColumnCapExponent).run (rows, columns)
    rationalPairedPivotGatherMinorProgram.run (rows, columns) =
      rationalSelectedSubmatrixProgram.run
        ((rows, output.2.2), output.1.2) := by
  simp [rationalPairedPivotGatherMinorProgram]

end SymPlGH.Bridge
