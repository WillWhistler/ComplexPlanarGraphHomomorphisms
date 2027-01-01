module

public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptStep
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid fold of both Gaussian pivot transcripts

The physical input contains an initial Gaussian matrix/rank, the
initial printed pivot columns, the row-label and selected-row lists,
and a column schedule. A standard TM2 prints a unary cap from that
complete input and runs the paired pivot step in a capped fold.
The cap makes the program polynomial-time on every encoded input.
An all-prefix size bound proves exact ordinary-fold behavior on a
particular supplied source.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalPairedPivotTranscriptSourceFold.QL := listBitEncoding ratBitEncoding
open RationalPairedPivotTranscriptSourceFold
abbrev RationalPairedPivotTranscriptSourceFold.QLL := listBitEncoding QL
abbrev RationalPairedPivotTranscriptSourceFold.N := natBitEncoding
abbrev RationalPairedPivotTranscriptSourceFold.NL := listBitEncoding N
abbrev RationalPairedPivotTranscriptSourceFold.Gaussian := prodBitEncoding N QLL
abbrev RationalPairedPivotTranscriptSourceFold.ColumnState := prodBitEncoding Gaussian NL
abbrev RationalPairedPivotTranscriptSourceFold.RowState := prodBitEncoding NL NL
abbrev RationalPairedPivotTranscriptSourceFold.State := prodBitEncoding ColumnState RowState
abbrev RationalPairedPivotTranscriptSourceFold.Source := inputEncoding State N
abbrev RationalPairedPivotTranscriptSourceFold.PairedStateRaw :=
  ((ℕ × List (List ℚ)) × List ℕ) × (List ℕ × List ℕ)

/-- A source-paid standard-TM2 fold of the paired column and row
pivot transcripts. Initial row labels are part of the supplied input;
the source-specific caller must print its intended initial list. -/
noncomputable def rationalPairedPivotTranscriptSourceFold
    (capConstant capExponent stepConstant stepExponent : ℕ) :
    Program (PairedStateRaw × List ℕ) PairedStateRaw Source State := by
  let initial := projectFirst State NL
  let columns := projectSecond State NL
  let cap := physicalMonomialBudget Source capConstant capExponent
  let input := (cap.fanout initial).fanout columns
  exact (projectSecond unaryNatBitEncoding State).comp
    ((cappedThreadFold State N
      (rationalPairedPivotTranscriptStep stepConstant stepExponent)
      (((0, []), []), ([], []))).comp input)

/-- The source-paid paired fold runs the capped paired fold with the cap printed from the input
    size. -/
@[simp] theorem rationalPairedPivotTranscriptSourceFold_run
    (capConstant capExponent stepConstant stepExponent : ℕ)
    (initial : PairedStateRaw)
    (columns : List ℕ) :
    (rationalPairedPivotTranscriptSourceFold
      capConstant capExponent stepConstant stepExponent).run
        (initial, columns) =
      ((cappedThreadFold State N
        (rationalPairedPivotTranscriptStep
          stepConstant stepExponent)
        (((0, []), []), ([], []))).run
          ((capConstant *
              (Source.size (initial, columns) + 1) ^
                capExponent, initial), columns)).2 := by
  change ((cappedThreadFold State N
    (rationalPairedPivotTranscriptStep
      stepConstant stepExponent)
    (((0, []), []), ([], []))).run
      (((physicalMonomialBudget Source capConstant
        capExponent).run (initial, columns), initial), columns)).2 = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Complexity.Structured
