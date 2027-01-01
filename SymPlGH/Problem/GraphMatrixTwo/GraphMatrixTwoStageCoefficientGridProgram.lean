module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalGridCoefficientsProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Problem.GraphMatrixBG.GraphMatrixBGCloneNaturalNormalizationProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.RationalListSum

/-!
# Costed two-stage coefficient extraction

The first stage interpolates each physical inner row and retains all
coefficients. At column `d`, the second stage divides the coefficient
in outer row `k` by a fixed nonzero ratio to the power `k*d`, takes the
constant coefficient across the outer nodes, and sums over all physical
columns. Row and column positions are capped by the framed node lists
before conversion to unary exponents. The machine is total on ragged
grids; exact recovery uses rectangular grids and distinct nodes.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixTwoStageCoefficientGridProgram.N := natBitEncoding
open GraphMatrixTwoStageCoefficientGridProgram
abbrev GraphMatrixTwoStageCoefficientGridProgram.U := unaryNatBitEncoding
abbrev Q_graphMatrixTwoStageCoefficientGridProgram := ratBitEncoding
abbrev GraphMatrixTwoStageCoefficientGridProgram.QR := listBitEncoding Q_graphMatrixTwoStageCoefficientGridProgram
abbrev GraphMatrixTwoStageCoefficientGridProgram.QG := listBitEncoding QR

/-- Interpolate every physical inner row against a retained node row. -/
noncomputable def rationalGridCoefficientRowsProgram :
    Program (List ℚ × List (List ℚ)) (List (List ℚ))
      (prodBitEncoding QR QG) QG :=
  retainedWordRow rationalGridCoefficientsProgram

/-- The row coefficients program applies the grid coefficients program on `nodes` to every row. -/
@[simp] theorem rationalGridCoefficientRowsProgram_run
    (nodes : List ℚ) (rows : List (List ℚ)) :
    rationalGridCoefficientRowsProgram.run (nodes, rows) =
      rows.map fun row =>
        rationalGridCoefficientsProgram.run (nodes, row) :=
  rfl

abbrev CellRetained := ℕ × (ℕ × ℕ)
abbrev CellRetainedEncoding :=
  prodBitEncoding U (prodBitEncoding U N)
abbrev CellEntry := ℕ × List ℚ
abbrev GraphMatrixTwoStageCoefficientGridProgram.CellEntryEncoding := prodBitEncoding N QR
abbrev GraphMatrixTwoStageCoefficientGridProgram.CellInputEncoding :=
  prodBitEncoding CellRetainedEncoding CellEntryEncoding

/-- Select coefficient `d` in outer row `k` and remove the fixed
`theta^(k*d)` factor. -/
noncomputable def twoStageScaledCellProgram (theta : ℚ) :
    Program (CellRetained × CellEntry) ℚ
      CellInputEncoding Q_graphMatrixTwoStageCoefficientGridProgram := by
  let retained := projectFirst CellRetainedEncoding CellEntryEncoding
  let entry := projectSecond CellRetainedEncoding CellEntryEncoding
  let boundsAndIndex :=
    (projectSecond U (prodBitEncoding U N)).comp retained
  let kBound :=
    (projectFirst U (prodBitEncoding U N)).comp retained
  let dUnary := (projectFirst U N).comp boundsAndIndex
  let d := (projectSecond U N).comp boundsAndIndex
  let k := (projectFirst N QR).comp entry
  let coefficients := (projectSecond N QR).comp entry
  let kUnary := boundedBinaryToUnary.comp
    ((swapProduct U N).comp (kBound.fanout k))
  let exponent := mulUnary.comp (kUnary.fanout dUnary)
  let power := bgCloneRationalPowerUnaryProgram.comp
    ((constant CellInputEncoding Q_graphMatrixTwoStageCoefficientGridProgram theta).fanout exponent)
  let selected := (selectFramedListGetD Q_graphMatrixTwoStageCoefficientGridProgram 0).comp
    (d.fanout coefficients)
  exact rationalDivision.comp (selected.fanout power)

/-- The cell program divides the `d`-th coefficient by a power of `theta`. -/
@[simp] theorem twoStageScaledCellProgram_run
    (theta : ℚ) (kBound dUnary d k : ℕ)
    (coefficients : List ℚ) :
    (twoStageScaledCellProgram theta).run
      ((kBound, (dUnary, d)), (k, coefficients)) =
      coefficients[d]?.getD 0 /
        theta ^ (min k kBound * dUnary) := by
  simp [twoStageScaledCellProgram]

abbrev ColumnRetained := List ℚ × (ℕ × List (List ℚ))
abbrev ColumnRetainedEncoding :=
  prodBitEncoding QR (prodBitEncoding U QG)
abbrev ColumnEntry := ℕ × ℚ
abbrev ColumnEntryEncoding := prodBitEncoding N Q_graphMatrixTwoStageCoefficientGridProgram
abbrev GraphMatrixTwoStageCoefficientGridProgram.ColumnInputEncoding :=
  prodBitEncoding ColumnRetainedEncoding ColumnEntryEncoding

/-- For a physical inner-column position, form its corrected outer
sample row and extract the constant coefficient. -/
noncomputable def twoStageColumnConstantProgram (theta : ℚ) :
    Program (ColumnRetained × ColumnEntry) ℚ
      ColumnInputEncoding Q_graphMatrixTwoStageCoefficientGridProgram := by
  let retained :=
    projectFirst ColumnRetainedEncoding ColumnEntryEncoding
  let entry :=
    projectSecond ColumnRetainedEncoding ColumnEntryEncoding
  let leftNodes :=
    (projectFirst QR (prodBitEncoding U QG)).comp retained
  let tail :=
    (projectSecond QR (prodBitEncoding U QG)).comp retained
  let dBound := (projectFirst U QG).comp tail
  let coefficientRows := (projectSecond U QG).comp tail
  let d := (projectFirst N Q_graphMatrixTwoStageCoefficientGridProgram).comp entry
  let dUnary := boundedBinaryToUnary.comp
    ((swapProduct U N).comp (dBound.fanout d))
  let kBound := (framedListLengthUnary Q_graphMatrixTwoStageCoefficientGridProgram).comp leftNodes
  let cellRetained := kBound.fanout (dUnary.fanout d)
  let samples := (indexedRetainedWordRow
    (twoStageScaledCellProgram theta)).comp
      (cellRetained.fanout coefficientRows)
  let input := (constant ColumnInputEncoding N 0).fanout
    (leftNodes.fanout samples)
  exact rationalLagrangeCoefficientProgram.comp input

/-- The column program takes the constant coefficient of the interpolation of the scaled `d`-th
    coefficients. -/
@[simp] theorem twoStageColumnConstantProgram_run
    (theta : ℚ) (leftNodes : List ℚ)
    (dBound d : ℕ) (coefficientRows : List (List ℚ))
    (node : ℚ) :
    (twoStageColumnConstantProgram theta).run
      ((leftNodes, (dBound, coefficientRows)), (d, node)) =
      rationalLagrangeCoefficientProgram.run
        (0, (leftNodes,
          coefficientRows.mapIdx fun k row =>
            row[d]?.getD 0 /
              theta ^ (min k leftNodes.length * min d dBound))) := by
  simp [twoStageColumnConstantProgram]

/-- Framed grid input in outer-node, inner-node, row-major-samples
order. -/
abbrev TwoStageCoefficientGridInput :=
  List ℚ × (List ℚ × List (List ℚ))

/-- The bit encoding of `TwoStageCoefficientGridInput`. -/
abbrev twoStageCoefficientGridInputEncoding :
    BitEncoding TwoStageCoefficientGridInput :=
  prodBitEncoding QR (prodBitEncoding QR QG)

/-- Sum the constant coefficients obtained from all physical inner
coefficient columns after removing the fixed mixed factor. -/
noncomputable def twoStageCoefficientGridProgram (theta : ℚ) :
    Program TwoStageCoefficientGridInput ℚ
      twoStageCoefficientGridInputEncoding Q_graphMatrixTwoStageCoefficientGridProgram := by
  let leftNodes := projectFirst QR (prodBitEncoding QR QG)
  let tail := projectSecond QR (prodBitEncoding QR QG)
  let rightNodes := (projectFirst QR QG).comp tail
  let rows := (projectSecond QR QG).comp tail
  let coefficientRows := rationalGridCoefficientRowsProgram.comp
    (rightNodes.fanout rows)
  let dBound := (framedListLengthUnary Q_graphMatrixTwoStageCoefficientGridProgram).comp rightNodes
  let retained := leftNodes.fanout (dBound.fanout coefficientRows)
  let columns := (indexedRetainedWordRow
    (twoStageColumnConstantProgram theta)).comp
      (retained.fanout rightNodes)
  exact rationalListSum.comp columns

/-- The two-stage grid program sums, over the right nodes, the constant interpolation coefficients
    at the left nodes of the scaled grid coefficients of the rows. -/
@[simp] theorem twoStageCoefficientGridProgram_run
    (theta : ℚ) (leftNodes rightNodes : List ℚ)
    (rows : List (List ℚ)) :
    (twoStageCoefficientGridProgram theta).run
      (leftNodes, rightNodes, rows) =
      ((rightNodes.mapIdx fun d _ =>
        rationalLagrangeCoefficientProgram.run
          (0, (leftNodes,
            (rows.map fun row =>
              rationalGridCoefficientsProgram.run
                (rightNodes, row)).mapIdx fun k coefficients =>
                coefficients[d]?.getD 0 /
                  theta ^ (min k leftNodes.length * d))))).sum := by
  simp only [twoStageCoefficientGridProgram,
    Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run,
    rationalGridCoefficientRowsProgram_run,
    framedListLengthUnary_run,
    indexedRetainedWordRow_run, rationalListSum_run,
    twoStageColumnConstantProgram_run]
  apply congrArg List.sum
  rw [List.mapIdx_eq_ofFn, List.mapIdx_eq_ofFn]
  apply List.ofFn_inj.mpr
  funext index
  congr 1
  simp

end SymPlGH.Problem.GraphMatrix
