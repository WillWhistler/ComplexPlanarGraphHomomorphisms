module

public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptSourceFold
public import SymPlGH.Complexity.Structured.FramedListPrefixRange

/-!
# Canonical source word for the paired Gaussian transcript

The initial original-row labels are printed as the positions of the
physically present matrix rows. This construction pays for the range
from the framed matrix word; it does not expand an untrusted binary
row count. It initializes rank and both pivot lists to zero/empty,
retains the supplied column schedule, and feeds the source-capped
paired fold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalPairedPivotTranscriptCanonicalSource.QL := listBitEncoding ratBitEncoding
open RationalPairedPivotTranscriptCanonicalSource
abbrev RationalPairedPivotTranscriptCanonicalSource.QLL := listBitEncoding QL
abbrev RationalPairedPivotTranscriptCanonicalSource.N := natBitEncoding
abbrev RationalPairedPivotTranscriptCanonicalSource.NL := listBitEncoding N
abbrev RationalPairedPivotTranscriptCanonicalSource.Gaussian := prodBitEncoding N QLL
abbrev RationalPairedPivotTranscriptCanonicalSource.ColumnState := prodBitEncoding Gaussian NL
abbrev RationalPairedPivotTranscriptCanonicalSource.RowState := prodBitEncoding NL NL
abbrev RationalPairedPivotTranscriptCanonicalSource.State := prodBitEncoding ColumnState RowState
abbrev RationalPairedPivotTranscriptCanonicalSource.Source := inputEncoding State N
abbrev RationalPairedPivotTranscriptCanonicalSource.Input := prodBitEncoding QLL NL
abbrev RationalPairedPivotTranscriptCanonicalSource.PairedStateRaw :=
  ((ℕ × List (List ℚ)) × List ℕ) × (List ℕ × List ℕ)

/-- Print the indices of every physically present rational-matrix
row as canonically framed binary naturals. -/
noncomputable def rationalMatrixRowPositions :
    Program (List (List ℚ)) (List ℕ) QLL NL :=
  (framedPrefixRange QL).comp
    ((lengthFramedList QL).fanout (Program.identity QLL))

/-- The program lists the row positions of the matrix. -/
@[simp] theorem rationalMatrixRowPositions_run
    (rows : List (List ℚ)) :
    rationalMatrixRowPositions.run rows = List.range rows.length := by
  simp [rationalMatrixRowPositions]

/-- The source-paid initial paired state uses the physical row list
to print its original-row labels. -/
noncomputable def rationalPairedPivotCanonicalInitial :
    Program (List (List ℚ)) PairedStateRaw QLL State := by
  let rank := constant QLL N 0
  let gaussian := rank.fanout (Program.identity QLL)
  let pivotColumns := constant QLL NL ([] : List ℕ)
  let columnState := gaussian.fanout pivotColumns
  let selectedRows := constant QLL NL ([] : List ℕ)
  let rowState := rationalMatrixRowPositions.fanout selectedRows
  exact columnState.fanout rowState

/-- The canonical initial state has rank zero, empty transcripts and labels `0, …, m - 1`. -/
@[simp] theorem rationalPairedPivotCanonicalInitial_run
    (rows : List (List ℚ)) :
    rationalPairedPivotCanonicalInitial.run rows =
      (((0, rows), []), (List.range rows.length, [])) := by
  simp [rationalPairedPivotCanonicalInitial]

/-- Retain the supplied column schedule alongside the physically
printed canonical initial paired state. -/
noncomputable def rationalPairedPivotCanonicalInput :
    Program (List (List ℚ) × List ℕ)
      (PairedStateRaw × List ℕ) Input Source :=
  (rationalPairedPivotCanonicalInitial.comp
    (projectFirst QLL NL)).fanout (projectSecond QLL NL)

/-- The canonical input starts with rank zero, empty transcripts and original-row labels `0, …, m -
    1`. -/
@[simp] theorem rationalPairedPivotCanonicalInput_run
    (rows : List (List ℚ)) (columns : List ℕ) :
    rationalPairedPivotCanonicalInput.run (rows, columns) =
      ((((0, rows), []), (List.range rows.length, [])), columns) := by
  simp [rationalPairedPivotCanonicalInput]

/-- A standard-TM2 source-paid paired Gaussian transcript, with
canonical original-row labels generated from the matrix frames. -/
noncomputable def rationalPairedPivotCanonicalSourceFold
    (capConstant capExponent stepConstant stepExponent : ℕ) :
    Program (List (List ℚ) × List ℕ) PairedStateRaw Input State :=
  (rationalPairedPivotTranscriptSourceFold
    capConstant capExponent stepConstant stepExponent).comp
      rationalPairedPivotCanonicalInput

/-- The canonical source fold runs the paired transcript fold from the canonical initial state. -/
@[simp] theorem rationalPairedPivotCanonicalSourceFold_run
    (capConstant capExponent stepConstant stepExponent : ℕ)
    (rows : List (List ℚ)) (columns : List ℕ) :
    (rationalPairedPivotCanonicalSourceFold
      capConstant capExponent stepConstant stepExponent).run
        (rows, columns) =
      (rationalPairedPivotTranscriptSourceFold
        capConstant capExponent stepConstant stepExponent).run
        ((((0, rows), []), (List.range rows.length, [])), columns) := by
  simp [rationalPairedPivotCanonicalSourceFold]

end SymPlGH.Complexity.Structured
