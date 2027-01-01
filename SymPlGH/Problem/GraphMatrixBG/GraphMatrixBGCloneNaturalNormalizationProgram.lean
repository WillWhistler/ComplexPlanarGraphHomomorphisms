module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixBivariateRationalGridRecoveryProgram
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGTwinCloneBISSemantics
public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery
public import Mathlib.Algebra.Order.Field.Basic
public import SymPlGH.Problem.Bipartite.BipartiteIndependentSetSource
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGTwinCloneQuery

public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.RationalListProduct
public import SymPlGH.Complexity.Structured.RationalNormalization
public import SymPlGH.Complexity.Structured.VariableInterpolationArithmetic
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryRange

/-!
# Costed normalization of natural clone-grid answers

The physical input is a checked #BIS source and a row-major framed
natural answer grid. The source's unary shore counts determine two
fixed-base powers. Indexed framed row maps use each physical row's
length to cap the conversion of its zero-based index to a positive
unary exponent. Every answer is cast to a rational and divided by
the inactive-label baseline. The program is total on ragged grids.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.BipartiteIndependentSet
open scoped Classical BigOperators

abbrev GraphMatrixBGCloneNaturalNormalizationProgram.N := natBitEncoding
open GraphMatrixBGCloneNaturalNormalizationProgram
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.U := unaryNatBitEncoding
abbrev Q_graphMatrixBGCloneNaturalNormalizationProgram := ratBitEncoding
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.NU := listBitEncoding unitBitEncoding
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.NR := listBitEncoding N
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.NG := listBitEncoding NR
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.QR := listBitEncoding Q_graphMatrixBGCloneNaturalNormalizationProgram
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.QG := listBitEncoding QR
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.Counts := prodBitEncoding U U
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.Bases := prodBitEncoding Q_graphMatrixBGCloneNaturalNormalizationProgram Q_graphMatrixBGCloneNaturalNormalizationProgram
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.RawEdges :=
  listBitEncoding (prodBitEncoding N N)
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.RawTail := prodBitEncoding U RawEdges
noncomputable abbrev GraphMatrixBGCloneNaturalNormalizationProgram.Source :=
  BipartiteIndependentSet.bitEncoding

/-- A costed source-only reader for the two unary-declared shore
counts. It does not use edge occurrences. -/
noncomputable def bgCloneBISCountsProgram :
    Program BipartiteIndependentSet.Code (ℕ × ℕ)
      Source Counts := by
  let first := projectFirst U RawTail
  let second :=
    (projectFirst U RawEdges).comp (projectSecond U RawTail)
  let raw := first.fanout second
  have hpoly : PolytimeComputable Source Counts
      (fun source : BipartiteIndependentSet.Code =>
        (BipartiteIndependentSet.leftCount source,
         BipartiteIndependentSet.rightCount source)) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := fun source : BipartiteIndependentSet.Code =>
        (BipartiteIndependentSet.leftCount source,
         BipartiteIndependentSet.rightCount source))
      (raw := raw.polytime)
    · intro source
      rfl
    · intro source
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The counts program returns the left and right counts. -/
@[simp] theorem bgCloneBISCountsProgram_run
    (source : BipartiteIndependentSet.Code) :
    bgCloneBISCountsProgram.run source =
      (BipartiteIndependentSet.leftCount source,
       BipartiteIndependentSet.rightCount source) := rfl

/-- A unary-marked rational power, constructed from the
costed rational list product. -/
noncomputable def bgCloneRationalPowerMarkersProgram :
    Program (ℚ × List Unit) ℚ
      (prodBitEncoding Q_graphMatrixBGCloneNaturalNormalizationProgram NU) Q_graphMatrixBGCloneNaturalNormalizationProgram :=
  rationalListProduct.comp
    (retainedWordRow (projectFirst Q_graphMatrixBGCloneNaturalNormalizationProgram unitBitEncoding))

/-- The marker power program returns `base ^ markers.length`. -/
@[simp] theorem bgCloneRationalPowerMarkersProgram_run
    (base : ℚ) (markers : List Unit) :
    bgCloneRationalPowerMarkersProgram.run (base, markers) =
      base ^ markers.length := by
  simp [bgCloneRationalPowerMarkersProgram,
    List.prod_replicate]

/-- The same rational power with an explicitly unary natural exponent. -/
noncomputable def bgCloneRationalPowerUnaryProgram :
    Program (ℚ × ℕ) ℚ (prodBitEncoding Q_graphMatrixBGCloneNaturalNormalizationProgram U) Q_graphMatrixBGCloneNaturalNormalizationProgram :=
  bgCloneRationalPowerMarkersProgram.comp
    (unaryMarkers.mapSecond Q_graphMatrixBGCloneNaturalNormalizationProgram)

/-- The unary power program returns `base ^ exponent`. -/
@[simp] theorem bgCloneRationalPowerUnaryProgram_run
    (base : ℚ) (exponent : ℕ) :
    bgCloneRationalPowerUnaryProgram.run (base, exponent) =
      base ^ exponent := by
  simp [bgCloneRationalPowerUnaryProgram, unaryMarkers]

/-- Both fixed-base powers are source-paid because the shore counts
are unary in the checked #BIS source word. -/
noncomputable def bgCloneBISBasePowersProgram (a b c : ℕ) :
    Program BipartiteIndependentSet.Code (ℚ × ℚ)
      Source Bases := by
  let counts := bgCloneBISCountsProgram
  let left := (projectFirst U U).comp counts
  let right := (projectSecond U U).comp counts
  let leftBase := constant Source Q_graphMatrixBGCloneNaturalNormalizationProgram ((a + c : ℕ) : ℚ)
  let rightBase := constant Source Q_graphMatrixBGCloneNaturalNormalizationProgram ((b + c : ℕ) : ℚ)
  exact (bgCloneRationalPowerUnaryProgram.comp
      (leftBase.fanout left)).fanout
    (bgCloneRationalPowerUnaryProgram.comp
      (rightBase.fanout right))

/-- The base powers program computes the normalising powers. -/
@[simp] theorem bgCloneBISBasePowersProgram_run
    (a b c : ℕ) (source : BipartiteIndependentSet.Code) :
    (bgCloneBISBasePowersProgram a b c).run source =
      (((a + c : ℕ) : ℚ) ^
          BipartiteIndependentSet.leftCount source,
       ((b + c : ℕ) : ℚ) ^
          BipartiteIndependentSet.rightCount source) := by
  simp [bgCloneBISBasePowersProgram]

/-- Convert a zero-based binary position to a positive unary exponent,
using the framed row length as its physical cap. For an actual row
position `index`, the result is `index + 1`. -/
noncomputable def bgClonePositiveFramedIndexProgram :
    Program (ℕ × ℕ) ℕ (prodBitEncoding U N) U :=
  boundedBinaryToUnary.comp
    ((swapProduct U N).comp (successor.mapSecond U))

/-- The framed index is `min (index + 1) bound`. -/
@[simp] theorem bgClonePositiveFramedIndexProgram_run
    (bound index : ℕ) :
    bgClonePositiveFramedIndexProgram.run (bound, index) =
      min (index + 1) bound := by
  simp [bgClonePositiveFramedIndexProgram]

abbrev GraphMatrixBGCloneNaturalNormalizationProgram.CellContext := (ℚ × ℚ) × ℕ
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.CellContextEncoding := prodBitEncoding Bases U
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.CellEntryEncoding := prodBitEncoding N N
abbrev GraphMatrixBGCloneNaturalNormalizationProgram.CellInputEncoding :=
  prodBitEncoding CellContextEncoding CellEntryEncoding

/-- Normalize one physically indexed natural answer using the row's
precomputed left factor and the right base power. -/
noncomputable def bgCloneNaturalCellProgram :
    Program (CellContext × (ℕ × ℕ)) ℚ
      CellInputEncoding Q_graphMatrixBGCloneNaturalNormalizationProgram := by
  let context := projectFirst CellContextEncoding CellEntryEncoding
  let entry := projectSecond CellContextEncoding CellEntryEncoding
  let factors := (projectFirst Bases U).comp context
  let rowLength := (projectSecond Bases U).comp context
  let leftFactor := (projectFirst Q_graphMatrixBGCloneNaturalNormalizationProgram Q_graphMatrixBGCloneNaturalNormalizationProgram).comp factors
  let rightBase := (projectSecond Q_graphMatrixBGCloneNaturalNormalizationProgram Q_graphMatrixBGCloneNaturalNormalizationProgram).comp factors
  let columnIndex := (projectFirst N N).comp entry
  let answer := (projectSecond N N).comp entry
  let exponent := bgClonePositiveFramedIndexProgram.comp
    (rowLength.fanout columnIndex)
  let rightFactor := bgCloneRationalPowerUnaryProgram.comp
    (rightBase.fanout exponent)
  let denominator := rationalMultiplication.comp
    (leftFactor.fanout rightFactor)
  let rationalAnswer := naturalToRational.comp answer
  exact rationalDivision.comp
    (rationalAnswer.fanout denominator)

/-- The cell program sends `answer` at position `index` to `answer / (leftFactor * rightBase ^ min
    (index + 1) rowLength)`. -/
@[simp] theorem bgCloneNaturalCellProgram_run
    (leftFactor rightBase : ℚ) (rowLength index answer : ℕ) :
    bgCloneNaturalCellProgram.run
      (((leftFactor, rightBase), rowLength),
        (index, answer)) =
      (answer : ℚ) /
        (leftFactor * rightBase ^ min (index + 1) rowLength) := by
  simp [bgCloneNaturalCellProgram]

abbrev OuterEntryEncoding := prodBitEncoding N NR
abbrev OuterInputEncoding :=
  prodBitEncoding CellContextEncoding OuterEntryEncoding

/-- Normalize every natural answer in one physically framed row. -/
noncomputable def bgCloneNaturalRowProgram :
    Program (CellContext × (ℕ × List ℕ)) (List ℚ)
      OuterInputEncoding QR := by
  let context := projectFirst CellContextEncoding OuterEntryEncoding
  let entry := projectSecond CellContextEncoding OuterEntryEncoding
  let bases := (projectFirst Bases U).comp context
  let outerBound := (projectSecond Bases U).comp context
  let leftBase := (projectFirst Q_graphMatrixBGCloneNaturalNormalizationProgram Q_graphMatrixBGCloneNaturalNormalizationProgram).comp bases
  let rightBase := (projectSecond Q_graphMatrixBGCloneNaturalNormalizationProgram Q_graphMatrixBGCloneNaturalNormalizationProgram).comp bases
  let rowIndex := (projectFirst N NR).comp entry
  let answers := (projectSecond N NR).comp entry
  let rowLength := (framedListLengthUnary N).comp answers
  let leftExponent := bgClonePositiveFramedIndexProgram.comp
    (outerBound.fanout rowIndex)
  let leftFactor := bgCloneRationalPowerUnaryProgram.comp
    (leftBase.fanout leftExponent)
  let cellContext := (leftFactor.fanout rightBase).fanout rowLength
  exact (indexedRetainedWordRow bgCloneNaturalCellProgram).comp
    (cellContext.fanout answers)

/-- The row program divides the answer at position `index` of row `rowIndex` by `leftBase ^ min
    (rowIndex + 1) outerBound * rightBase ^ min (index + 1) answers.length`. -/
@[simp] theorem bgCloneNaturalRowProgram_run
    (leftBase rightBase : ℚ) (outerBound rowIndex : ℕ)
    (answers : List ℕ) :
    bgCloneNaturalRowProgram.run
      (((leftBase, rightBase), outerBound),
        (rowIndex, answers)) =
      answers.mapIdx fun index (answer : ℕ) =>
        (answer : ℚ) /
          (leftBase ^ min (rowIndex + 1) outerBound *
            rightBase ^ min (index + 1) answers.length) := by
  simp only [bgCloneNaturalRowProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    framedListLengthUnary_run,
    bgClonePositiveFramedIndexProgram_run,
    bgCloneRationalPowerUnaryProgram_run,
    indexedRetainedWordRow_run,
    bgCloneNaturalCellProgram_run]

/-- The complete physical input is a checked #BIS source paired with
the full row-major natural oracle-response grid. -/
abbrev BGCloneNaturalGridInput :=
  BipartiteIndependentSet.Code × List (List ℕ)

/-- The bit encoding of `BGCloneNaturalGridInput`, as pairs of `Source` and `NG`. -/
noncomputable abbrev bgCloneNaturalGridInputEncoding :
    BitEncoding BGCloneNaturalGridInput :=
  prodBitEncoding Source NG

/-- Source-plus-full-response standard-TM2 normalization. It
preserves the outer row count and each row's length on every input. -/
noncomputable def bgCloneNaturalGridNormalizationProgram
    (a b c : ℕ) :
    Program BGCloneNaturalGridInput (List (List ℚ))
      bgCloneNaturalGridInputEncoding QG := by
  let source := projectFirst Source NG
  let grid := projectSecond Source NG
  let bases := (bgCloneBISBasePowersProgram a b c).comp source
  let outerBound := (framedListLengthUnary NR).comp grid
  let context := bases.fanout outerBound
  exact (indexedRetainedWordRow bgCloneNaturalRowProgram).comp
    (context.fanout grid)

/-- The grid program divides the answer in row `i`, column `j` by `((a + c) ^ leftCount source) ^
    min (i + 1) m * ((b + c) ^ rightCount source) ^ min (j + 1) l`, where `m` is the number of rows
    and `l` the length of row `i`. -/
@[simp] theorem bgCloneNaturalGridNormalizationProgram_run
    (a b c : ℕ)
    (source : BipartiteIndependentSet.Code)
    (answers : List (List ℕ)) :
    (bgCloneNaturalGridNormalizationProgram a b c).run
        (source, answers) =
      answers.mapIdx fun rowIndex row =>
        row.mapIdx fun columnIndex (answer : ℕ) =>
          (answer : ℚ) /
            ((((a + c : ℕ) : ℚ) ^
                BipartiteIndependentSet.leftCount source) ^
                  min (rowIndex + 1) answers.length *
             (((b + c : ℕ) : ℚ) ^
                BipartiteIndependentSet.rightCount source) ^
                  min (columnIndex + 1) row.length) := by
  simp [bgCloneNaturalGridNormalizationProgram]

end SymPlGH.Problem.GraphMatrix
