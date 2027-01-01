module

public import SymPlGH.Complexity.Structured.RationalIdentityAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.RationalAugmentedRowsProgram
public import SymPlGH.Complexity.Structured.RationalMatrixGaussianSourceFold
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptCanonicalSource
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.FramedListSplitAt

/-!
# Physical two-pass rational inverse candidate

The program forms `[M | I | 0]`, sweeps the coefficient columns in
increasing order, reverses the rows, sweeps those columns in
decreasing order, reverses the rows again, and extracts the right
block. Both sweeps use source-paid rational Gaussian machines.
Its output is an inverse candidate on every physical input; a finite
correctness theorem for nonsingular square matrices is separate.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalTwoPassInverseProgram.Q := ratBitEncoding
open RationalTwoPassInverseProgram
abbrev RationalTwoPassInverseProgram.QL := listBitEncoding Q
abbrev RationalTwoPassInverseProgram.QLL := listBitEncoding QL
abbrev RationalTwoPassInverseProgram.N := natBitEncoding
private abbrev NL := listBitEncoding N
abbrev RationalTwoPassInverseProgram.U := listBitEncoding unitBitEncoding
private abbrev State := prodBitEncoding N QLL

/-- Print one physical unit marker for each supplied matrix row. -/
noncomputable def rationalSquareRowMarkersProgram :
    Program (List (List ℚ)) (List Unit) QLL U :=
  mapFramedList (constant QL unitBitEncoding ())

/-- The program prints one marker per row. -/
@[simp] theorem rationalSquareRowMarkersProgram_run
    (rows : List (List ℚ)) :
    rationalSquareRowMarkersProgram.run rows =
      rows.map fun _ => () := by
  simp only [rationalSquareRowMarkersProgram,
    mapFramedList_run]

/-- Print one zero right-hand side per physically supplied row. -/
noncomputable def rationalZeroRightHandSidesProgram :
    Program (List (List ℚ)) (List ℚ) QLL QL :=
  mapFramedList (constant QL Q (0 : ℚ))

/-- The program prints one zero right-hand side per row. -/
@[simp] theorem rationalZeroRightHandSidesProgram_run
    (rows : List (List ℚ)) :
    rationalZeroRightHandSidesProgram.run rows =
      rows.map fun _ => (0 : ℚ) := by
  simp only [rationalZeroRightHandSidesProgram,
    mapFramedList_run]
  apply List.map_congr_left
  intro row _
  exact constant_run QL Q 0 row

/-- Extract exactly the right square block after a binary-count
split at the physical source dimension. The trailing zero RHS column
is excluded. -/
noncomputable def rationalRightBlockRowProgram :
    Program (ℕ × List ℚ) (List ℚ)
      (prodBitEncoding N QL) QL := by
  let source := Program.identity (prodBitEncoding N QL)
  let count := projectFirst N QL
  let suffix := (projectSecond QL QL).comp
    (splitAtFramedList Q)
  exact (takeFramedList Q).comp (count.fanout (suffix.comp source))

/-- The program reads the middle block of `count` entries of a row after its first `count` entries. -/
@[simp] theorem rationalRightBlockRowProgram_run
    (count : ℕ) (row : List ℚ) :
    rationalRightBlockRowProgram.run (count, row) =
      (row.drop count).take count := by
  simp [rationalRightBlockRowProgram]

/-- Run two source-paid Gaussian sweeps on the zero-RHS identity-augmented
tableau and return its right block. The step-cap parameters are fixed
when constructing the machine. -/
noncomputable def rationalTwoPassInverseProgram
    (stepConstant stepExponent : ℕ) :
    Program (List (List ℚ)) (List (List ℚ)) QLL QLL := by
  let source := Program.identity QLL
  let markers := rationalSquareRowMarkersProgram
  let augmented := rationalIdentityAugmentedRowsProgram.comp
    (source.fanout markers)
  let zeroRHS := rationalZeroRightHandSidesProgram.comp augmented
  let withZero := rationalAugmentedRowsProgram.comp
    (augmented.fanout zeroRHS)
  let schedule := rationalMatrixRowPositions
  let zero := constant QLL N 0
  let gaussian := rationalMatrixGaussianSourceFold
    32768 4 stepConstant stepExponent
  let first := gaussian.comp
    ((zero.fanout withZero).fanout schedule)
  let firstRows := (projectSecond N QLL).comp first
  let reverseRows := reverseFramedList QL
  let reversedSchedule := (reverseFramedList N).comp schedule
  let second := gaussian.comp
    ((zero.fanout (reverseRows.comp firstRows)).fanout
      reversedSchedule)
  let finalRows := reverseRows.comp
    ((projectSecond N QLL).comp second)
  let sourceCount := lengthFramedList QL
  exact (retainedWordRow rationalRightBlockRowProgram).comp
    (sourceCount.fanout finalRows)

/-- The complete physical machine is the displayed two Gaussian
sweeps followed by right-block extraction. -/
theorem rationalTwoPassInverseProgram_run
    (stepConstant stepExponent : ℕ)
    (rows : List (List ℚ)) :
    let markers := rows.map fun _ => ()
    let augmented :=
      rationalIdentityAugmentedRowsProgram.run (rows, markers)
    let withZero := rationalAugmentedRowsProgram.run
      (augmented, augmented.map fun _ => (0 : ℚ))
    let schedule := List.range rows.length
    let first :=
      (rationalMatrixGaussianSourceFold
        32768 4 stepConstant stepExponent).run
          ((0, withZero), schedule)
    let second :=
      (rationalMatrixGaussianSourceFold
        32768 4 stepConstant stepExponent).run
          ((0, first.2.reverse), schedule.reverse)
    (rationalTwoPassInverseProgram
        stepConstant stepExponent).run rows =
      second.2.reverse.map fun row =>
        (row.drop rows.length).take rows.length := by
  simp [rationalTwoPassInverseProgram]

end SymPlGH.Complexity.Structured
