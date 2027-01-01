module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetBISCenterQueryRowProgram
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGCloneNaturalNormalizationProgram
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic

/-!
# Costed normalization of positive two-state answer grids

For a checked source with `m` edge occurrences, the unequal-diagonal
chart divides answer `(k,t)` by `a^(k*m)*(a+b)^(2*m*t)`; the equal-
diagonal hub chart divides it by `2*a^(k*m+2*m*t)`. The fixed Boolean
`hub` selects the latter formula. The machine is total on ragged grids:
each physical row and column index is capped by that framed row's
length before unary arithmetic.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.N := natBitEncoding
open GraphMatrixPositiveTwoStateGridNormalizationProgram
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.U := unaryNatBitEncoding
abbrev Q_graphMatrixPositiveTwoStateGridNormalizationProgram := ratBitEncoding
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.NR := listBitEncoding N
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.NG := listBitEncoding NR
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.QR := listBitEncoding Q_graphMatrixPositiveTwoStateGridNormalizationProgram
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.QG := listBitEncoding QR

abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.CellContext := (ℕ × ℕ) × ℕ
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.CellContextEncoding :=
  prodBitEncoding (prodBitEncoding U U) U
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.CellEntryEncoding := prodBitEncoding N N
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.CellInputEncoding :=
  prodBitEncoding CellContextEncoding CellEntryEncoding

/-- One physically indexed natural answer divided by the selected
fixed-matrix baseline. -/
noncomputable def positiveTwoStateGridCellProgram
    (a b _c : ℕ) (hub : Bool) :
    Program (CellContext × (ℕ × ℕ)) ℚ
      CellInputEncoding Q_graphMatrixPositiveTwoStateGridNormalizationProgram := by
  let context := projectFirst CellContextEncoding CellEntryEncoding
  let entry := projectSecond CellContextEncoding CellEntryEncoding
  let mk := (projectFirst (prodBitEncoding U U) U).comp context
  let m := (projectFirst U U).comp mk
  let k := (projectSecond U U).comp mk
  let columnBound :=
    (projectSecond (prodBitEncoding U U) U).comp context
  let t := (projectFirst N N).comp entry
  let answer := (projectSecond N N).comp entry
  let tUnary := boundedBinaryToUnary.comp
    ((swapProduct U N).comp (columnBound.fanout t))
  let firstExponent := mulUnary.comp (k.fanout m)
  let twiceM := addUnary.comp (m.fanout m)
  let secondExponent := mulUnary.comp (twiceM.fanout tUnary)
  let firstPower := bgCloneRationalPowerUnaryProgram.comp
    ((constant CellInputEncoding Q_graphMatrixPositiveTwoStateGridNormalizationProgram (a : ℚ)).fanout firstExponent)
  let secondBase : ℚ :=
    if hub then (a : ℚ) else ((a + b : ℕ) : ℚ)
  let secondPower := bgCloneRationalPowerUnaryProgram.comp
    ((constant CellInputEncoding Q_graphMatrixPositiveTwoStateGridNormalizationProgram secondBase).fanout secondExponent)
  let prefactor : ℚ := if hub then 2 else 1
  let denominator := rationalMultiplication.comp
    ((rationalMultiplication.comp
      ((constant CellInputEncoding Q_graphMatrixPositiveTwoStateGridNormalizationProgram prefactor).fanout
        firstPower)).fanout secondPower)
  exact rationalDivision.comp
    ((naturalToRational.comp answer).fanout denominator)

/-- The cell program divides `answer` by `h * a ^ (k * m) * s ^ (2 * m * min column columnBound)`,
    where `h` is `2` if `hub` holds and `1` otherwise, and `s` is `a` if `hub` holds and `a + b`
    otherwise. -/
@[simp] theorem positiveTwoStateGridCellProgram_run
    (a b c : ℕ) (hub : Bool)
    (m k columnBound column answer : ℕ) :
    (positiveTwoStateGridCellProgram a b c hub).run
      (((m, k), columnBound), (column, answer)) =
      (answer : ℚ) /
        ((if hub then (2 : ℚ) else 1) *
          (a : ℚ) ^ (k * m) *
          (if hub then (a : ℚ) else ((a + b : ℕ) : ℚ)) ^
            ((m + m) * min column columnBound)) := by
  simp [positiveTwoStateGridCellProgram]

abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.RowContext := ℕ × ℕ
abbrev RowContextEncoding := prodBitEncoding U U
abbrev RowEntryEncoding := prodBitEncoding N NR
abbrev GraphMatrixPositiveTwoStateGridNormalizationProgram.RowInputEncoding :=
  prodBitEncoding RowContextEncoding RowEntryEncoding

/-- Normalize one physical answer row using its index `k` and the
length of that same row as the column-index cap. -/
noncomputable def positiveTwoStateGridRowProgram
    (a b c : ℕ) (hub : Bool) :
    Program (RowContext × (ℕ × List ℕ)) (List ℚ)
      RowInputEncoding QR := by
  let context := projectFirst RowContextEncoding RowEntryEncoding
  let entry := projectSecond RowContextEncoding RowEntryEncoding
  let m := (projectFirst U U).comp context
  let outerBound := (projectSecond U U).comp context
  let rowIndex := (projectFirst N NR).comp entry
  let answers := (projectSecond N NR).comp entry
  let kUnary := boundedBinaryToUnary.comp
    ((swapProduct U N).comp (outerBound.fanout rowIndex))
  let columnBound := (framedListLengthUnary N).comp answers
  let cellContext := (m.fanout kUnary).fanout columnBound
  exact (indexedRetainedWordRow
    (positiveTwoStateGridCellProgram a b c hub)).comp
      (cellContext.fanout answers)

/-- The row program divides the answer in column `j` by `h * a ^ (min rowIndex outerBound * m) * s
    ^ (2 * m * min j answers.length)`, where `h` is `2` if `hub` holds and `1` otherwise, and `s`
    is `a` if `hub` holds and `a + b` otherwise. -/
@[simp] theorem positiveTwoStateGridRowProgram_run
    (a b c : ℕ) (hub : Bool)
    (m outerBound rowIndex : ℕ) (answers : List ℕ) :
    (positiveTwoStateGridRowProgram a b c hub).run
      ((m, outerBound), (rowIndex, answers)) =
      answers.mapIdx fun column (answer : ℕ) =>
        (answer : ℚ) /
          ((if hub then (2 : ℚ) else 1) *
            (a : ℚ) ^ (min rowIndex outerBound * m) *
            (if hub then (a : ℚ) else ((a + b : ℕ) : ℚ)) ^
              ((m + m) * min column answers.length)) := by
  simp only [positiveTwoStateGridRowProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    swapProduct_run,
    boundedBinaryToUnary_run,
    framedListLengthUnary_run,
    indexedRetainedWordRow_run,
    positiveTwoStateGridCellProgram_run]

/-- A checked source and a full framed natural-answer grid. -/
abbrev PositiveTwoStateNaturalGridInput := Code × List (List ℕ)

/-- The bit encoding of `PositiveTwoStateNaturalGridInput`, as pairs of `bitEncoding` and `NG`. -/
abbrev positiveTwoStateNaturalGridInputEncoding :
    BitEncoding PositiveTwoStateNaturalGridInput :=
  prodBitEncoding bitEncoding NG

/-- Source-plus-answer standard-TM2 grid normalizer. -/
noncomputable def positiveTwoStateNaturalGridNormalizationProgram
    (a b c : ℕ) (hub : Bool) :
    Program PositiveTwoStateNaturalGridInput (List (List ℚ))
      positiveTwoStateNaturalGridInputEncoding QG := by
  let source := projectFirst bitEncoding NG
  let grid := projectSecond bitEncoding NG
  let m := independentSetEdgeCountUnaryProgram.comp source
  let outerBound := (framedListLengthUnary NR).comp grid
  let context := m.fanout outerBound
  exact (indexedRetainedWordRow
    (positiveTwoStateGridRowProgram a b c hub)).comp
      (context.fanout grid)

/-- With `m` the number of edges of `source`, the normalization program divides the answer in row
    `i`, column `j` by `h * a ^ (min i (number of rows) * m) * s ^ (2 * m * min j (row length))`,
    where `h` is `2` if `hub` holds and `1` otherwise, and `s` is `a` if `hub` holds and `a + b`
    otherwise. -/
@[simp] theorem positiveTwoStateNaturalGridNormalizationProgram_run
    (a b c : ℕ) (hub : Bool)
    (source : Code) (answers : List (List ℕ)) :
    (positiveTwoStateNaturalGridNormalizationProgram a b c hub).run
        (source, answers) =
      answers.mapIdx fun rowIndex (row : List ℕ) =>
        row.mapIdx fun columnIndex (answer : ℕ) =>
          (answer : ℚ) /
            ((if hub then (2 : ℚ) else 1) *
              (a : ℚ) ^
                (min rowIndex answers.length *
                  (edgesOfCode source).length) *
              (if hub then (a : ℚ) else ((a + b : ℕ) : ℚ)) ^
                (((edgesOfCode source).length +
                  (edgesOfCode source).length) *
                    min columnIndex row.length)) := by
  simp only [positiveTwoStateNaturalGridNormalizationProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    framedListLengthUnary_run,
    independentSetEdgeCountUnaryProgram_run,
    indexedRetainedWordRow_run,
    positiveTwoStateGridRowProgram_run]

/-- Every physical index is within its own framed row. Thus the
actual printed cells use the exact `k,t` exponents even on ragged
input; no promise of rectangularity is needed for this identity. -/
theorem positiveTwoStateNaturalGridNormalizationProgram_run_indices
    (a b c : ℕ) (hub : Bool) (source : Code)
    (answers : List (List ℕ)) :
    (positiveTwoStateNaturalGridNormalizationProgram a b c hub).run
        (source, answers) =
      answers.mapIdx fun rowIndex row =>
        row.mapIdx fun columnIndex (answer : ℕ) =>
          (answer : ℚ) /
            ((if hub then (2 : ℚ) else 1) *
              (a : ℚ) ^
                (rowIndex * (edgesOfCode source).length) *
              (if hub then (a : ℚ) else ((a + b : ℕ) : ℚ)) ^
                (2 * (edgesOfCode source).length * columnIndex)) := by
  rw [positiveTwoStateNaturalGridNormalizationProgram_run]
  simp only [List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext rowIndex
  apply List.ofFn_inj.mpr
  funext columnIndex
  simp [two_mul]

/-- Unequal-diagonal normalization uses the leaf baseline from the
positive two-state chart. -/
theorem positiveTwoStateNaturalGridNormalizationProgram_unequal_run
    (a b c : ℕ) (source : Code)
    (answers : List (List ℕ)) :
    (positiveTwoStateNaturalGridNormalizationProgram a b c false).run
        (source, answers) =
      answers.mapIdx fun k row =>
        row.mapIdx fun t (answer : ℕ) =>
          (answer : ℚ) /
            ((a : ℚ) ^ (k * (edgesOfCode source).length) *
              ((a + b : ℕ) : ℚ) ^
                (2 * (edgesOfCode source).length * t)) := by
  simpa using
    (positiveTwoStateNaturalGridNormalizationProgram_run_indices
      a b c false source answers)

/-- Equal-diagonal hub normalization uses the combined exponent
`k*m+2*m*t` and the free hub-spin factor two. -/
theorem positiveTwoStateNaturalGridNormalizationProgram_equal_run
    (a b c : ℕ) (source : Code)
    (answers : List (List ℕ)) :
    (positiveTwoStateNaturalGridNormalizationProgram a b c true).run
        (source, answers) =
      answers.mapIdx fun k row =>
        row.mapIdx fun t (answer : ℕ) =>
          (answer : ℚ) /
            (2 * (a : ℚ) ^
              (k * (edgesOfCode source).length +
                2 * (edgesOfCode source).length * t)) := by
  rw [positiveTwoStateNaturalGridNormalizationProgram_run_indices]
  simp only [ite_true]
  simp only [List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext k
  apply List.ofFn_inj.mpr
  funext t
  simp [pow_add]
  ring

end SymPlGH.Problem.GraphMatrix
