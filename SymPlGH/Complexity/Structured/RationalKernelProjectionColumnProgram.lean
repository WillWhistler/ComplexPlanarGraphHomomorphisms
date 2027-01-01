module

public import SymPlGH.Complexity.Structured.RationalSelectedColumnScatterProgram
public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Source-paid kernel-projection column from a supplied minor inverse

The input supplies a rational row matrix, an inverse of its selected
square minor, selected column indices, one requested source column,
and target-coordinate markers. The standard TM2 prints the column of
`I − C Q A` using source-paid column extraction, matrix-vector
multiplication and selected-column scatter. Correctness of the
supplied inverse is a separate finite hypothesis.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalKernelProjectionColumnProgram.Q := ratBitEncoding
open RationalKernelProjectionColumnProgram
abbrev RationalKernelProjectionColumnProgram.QL := listBitEncoding Q
abbrev RationalKernelProjectionColumnProgram.QLL := listBitEncoding QL
abbrev RationalKernelProjectionColumnProgram.N := natBitEncoding
abbrev RationalKernelProjectionColumnProgram.NL := listBitEncoding N
abbrev RationalKernelProjectionColumnProgram.U := listBitEncoding unitBitEncoding
abbrev RationalKernelProjectionColumnProgram.Coeffs := prodBitEncoding NL QL
abbrev RationalKernelProjectionColumnProgram.Retained := prodBitEncoding Coeffs N
abbrev CoordinateInput := prodBitEncoding Retained N
abbrev RationalKernelProjectionColumnProgram.Matrices := prodBitEncoding QLL QLL
abbrev RationalKernelProjectionColumnProgram.Selection := prodBitEncoding NL N
abbrev RationalKernelProjectionColumnProgram.Source := prodBitEncoding Matrices Selection
abbrev RationalKernelProjectionColumnProgram.Input := prodBitEncoding Source U
abbrev RationalKernelProjectionColumnProgram.FamilyData := prodBitEncoding Matrices NL
abbrev RationalKernelProjectionColumnProgram.FamilyInput := prodBitEncoding FamilyData U
abbrev FamilyEntryInput :=
  prodBitEncoding FamilyInput N

/-- The requested coordinate of a supplied-inverse projection
column. -/
noncomputable def rationalProjectionCoordinateProgram :
    Program (((List ℕ × List ℚ) × ℕ) × ℕ) ℚ
      CoordinateInput Q := by
  let retained := projectFirst Retained N
  let index := projectSecond Retained N
  let columnsAndValues := (projectFirst Coeffs N).comp retained
  let target := (projectSecond Coeffs N).comp retained
  let selected := rationalSelectedColumnEntryProgram.comp
    (columnsAndValues.fanout index)
  let equals := equal.comp (index.fanout target)
  let one := constant CoordinateInput Q 1
  let zero := constant CoordinateInput Q 0
  let delta := (selectByBool Q).comp
    (equals.fanout (one.fanout zero))
  exact rationalSubtraction.comp (delta.fanout selected)

/-- The projection coordinate is the indicator of the target minus the scattered value at the
    index. -/
@[simp] theorem rationalProjectionCoordinateProgram_run
    (columns : List ℕ) (values : List ℚ)
    (target index : ℕ) :
    rationalProjectionCoordinateProgram.run
        (((columns, values), target), index) =
      (if index = target then 1 else 0) -
        rationalSelectedColumnEntryProgram.run
          ((columns, values), index) := by
  simp [rationalProjectionCoordinateProgram]

/-- Print one complete projection column from a supplied inverse
minor and a physically framed source matrix. -/
noncomputable def rationalKernelProjectionColumnProgram :
    Program (((List (List ℚ) × List (List ℚ)) ×
      (List ℕ × ℕ)) × List Unit)
      (List ℚ) Input QL := by
  let source := projectFirst Source U
  let markers := projectSecond Source U
  let matrices := (projectFirst Matrices Selection).comp source
  let selection := (projectSecond Matrices Selection).comp source
  let rows := (projectFirst QLL QLL).comp matrices
  let inverse := (projectSecond QLL QLL).comp matrices
  let columns := (projectFirst NL N).comp selection
  let target := (projectSecond NL N).comp selection
  let sourceColumn := rationalColumnProgram.comp
    (rows.fanout target)
  let weights := rationalMatrixVectorProgram.comp
    (inverse.fanout sourceColumn)
  let retained := (columns.fanout weights).fanout target
  let targets := unaryRange.comp
    ((framedListLengthUnary unitBitEncoding).comp markers)
  exact (retainedWordRow rationalProjectionCoordinateProgram).comp
    (retained.fanout targets)

/-- The program prints the target column of the kernel projection `I - C Q A` built from the
    supplied minor inverse `Q`. -/
@[simp] theorem rationalKernelProjectionColumnProgram_run
    (rows inverse : List (List ℚ))
    (columns : List ℕ) (target : ℕ)
    (markers : List Unit) :
    rationalKernelProjectionColumnProgram.run
        (((rows, inverse), (columns, target)), markers) =
      (List.range markers.length).map fun index =>
        (if index = target then 1 else 0) -
          rationalSelectedColumnEntryProgram.run
            ((columns,
              rationalMatrixVectorProgram.run
                (inverse, rationalColumnProgram.run
                  (rows, target))), index) := by
  simp [rationalKernelProjectionColumnProgram]

/-- Supply one source column index to the checked projection-column
printer while retaining the matrix, inverse and output markers. -/
noncomputable def rationalKernelProjectionFamilyEntryProgram :
    Program ((((List (List ℚ) × List (List ℚ)) ×
      List ℕ) × List Unit) × ℕ)
      (List ℚ) FamilyEntryInput QL := by
  let retained := projectFirst FamilyInput N
  let target := projectSecond FamilyInput N
  let data := (projectFirst FamilyData U).comp retained
  let markers := (projectSecond FamilyData U).comp retained
  let matrices := (projectFirst Matrices NL).comp data
  let columns := (projectSecond Matrices NL).comp data
  exact rationalKernelProjectionColumnProgram.comp
    ((matrices.fanout (columns.fanout target)).fanout markers)

/-- The family entry at a target is the kernel projection column at that target. -/
@[simp] theorem rationalKernelProjectionFamilyEntryProgram_run
    (rows inverse : List (List ℚ))
    (columns : List ℕ) (markers : List Unit)
    (target : ℕ) :
    rationalKernelProjectionFamilyEntryProgram.run
        ((((rows, inverse), columns), markers), target) =
      rationalKernelProjectionColumnProgram.run
        (((rows, inverse), (columns, target)), markers) := by
  simp [rationalKernelProjectionFamilyEntryProgram]

/-- Print the projection columns for every physically marked source
coordinate, in source-column order. -/
noncomputable def rationalKernelProjectionColumnsProgram :
    Program (((List (List ℚ) × List (List ℚ)) ×
      List ℕ) × List Unit)
      (List (List ℚ)) FamilyInput QLL := by
  let markers := projectSecond FamilyData U
  let targets := unaryRange.comp
    ((framedListLengthUnary unitBitEncoding).comp markers)
  exact (retainedWordRow
    rationalKernelProjectionFamilyEntryProgram).comp
    ((Program.identity FamilyInput).fanout targets)

/-- The program prints all columns of the kernel projection, one per marker. -/
@[simp] theorem rationalKernelProjectionColumnsProgram_run
    (rows inverse : List (List ℚ))
    (columns : List ℕ) (markers : List Unit) :
    rationalKernelProjectionColumnsProgram.run
        (((rows, inverse), columns), markers) =
      (List.range markers.length).map fun target =>
        rationalKernelProjectionColumnProgram.run
          (((rows, inverse), (columns, target)), markers) := by
  simp [rationalKernelProjectionColumnsProgram]

end SymPlGH.Complexity.Structured
