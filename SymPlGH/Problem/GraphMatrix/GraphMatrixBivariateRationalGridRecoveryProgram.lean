module

public import SymPlGH.Core.Finite.FiniteLagrangePowerRecovery
public import SymPlGH.Problem.GraphMatrix.GraphMatrixVariableRationalVandermonde
public import SymPlGH.Statement.LagrangeSamplePolynomialCorrect
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Costed rational grid recovery at one

The physical input is a framed triple: left node row, right node row,
and a row-major list of rational sample rows. A one-variable client
interpolates each right row, then the same client interpolates the
left result row. Every program is total on malformed lengths and
duplicate nodes; exactness is stated for distinct rectangular grids.
The `Program` cost is measured in the complete framed input. A
source-paid query reduction must bound printed nodes by its source
and the complete sample grid by its response transcript.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

noncomputable abbrev P_graphMatrixBivariateRationalGridRecoveryProgram :=
  SymPlGH.Problem.rationalVandermondePresentation
abbrev Q_graphMatrixBivariateRationalGridRecoveryProgram := ratBitEncoding
abbrev Row_graphMatrixBivariateRationalGridRecoveryProgram := listBitEncoding Q_graphMatrixBivariateRationalGridRecoveryProgram
abbrev GraphMatrixBivariateRationalGridRecoveryProgram.Grid := listBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram
open GraphMatrixBivariateRationalGridRecoveryProgram

/-- The two physically framed node rows and the row-major rational
sample grid. No length invariant is built into the raw input type. -/
abbrev BivariateRationalGridInput :=
  List ℚ × (List ℚ × List (List ℚ))

/-- The bit encoding of `BivariateRationalGridInput`. -/
abbrev bivariateRationalGridInputEncoding :
    BitEncoding BivariateRationalGridInput :=
  prodBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram (prodBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram Grid)

/-- Costed interpolation of arbitrary rational point samples,
followed by evaluating the resulting polynomial at one. -/
noncomputable def rationalGridEvalOneProgram :
    Program (List ℚ × List ℚ) ℚ
      (prodBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram Row_graphMatrixBivariateRationalGridRecoveryProgram) Q_graphMatrixBivariateRationalGridRecoveryProgram := by
  let toField : Program (List ℚ) (List P_graphMatrixBivariateRationalGridRecoveryProgram.K)
      Row_graphMatrixBivariateRationalGridRecoveryProgram (listBitEncoding P_graphMatrixBivariateRationalGridRecoveryProgram.bitEncoding) :=
    mapFramedList P_graphMatrixBivariateRationalGridRecoveryProgram.rationalScalarProgram
  let inputFields :=
    (toField.mapSecond (listBitEncoding P_graphMatrixBivariateRationalGridRecoveryProgram.bitEncoding)).comp
      (toField.mapFirst Row_graphMatrixBivariateRationalGridRecoveryProgram)
  let interpolate := P_graphMatrixBivariateRationalGridRecoveryProgram.lagrangeSamplePolynomialProgram.comp inputFields
  let coefficients := (mapFramedList P_graphMatrixBivariateRationalGridRecoveryProgram.rationalRetractionProgram).comp
    interpolate
  exact rationalListSum.comp coefficients

/-- The evaluate-at-one program returns the sum of the Lagrange sample polynomial's output on
    `nodes` and `samples`. -/
@[simp] theorem rationalGridEvalOneProgram_run
    (nodes samples : List ℚ) :
    rationalGridEvalOneProgram.run (nodes, samples) =
      (P_graphMatrixBivariateRationalGridRecoveryProgram.lagrangeSamplePolynomialProgram.run
        (nodes, samples)).sum := by
  simp only [rationalGridEvalOneProgram, Program.comp_run,
    rationalListSum_run, mapFramedList_run,
    Program.mapFirst_run, Program.mapSecond_run]
  have hscalar (xs : List ℚ) :
      xs.map P_graphMatrixBivariateRationalGridRecoveryProgram.rationalScalarProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  have hret (xs : List ℚ) :
      xs.map P_graphMatrixBivariateRationalGridRecoveryProgram.rationalRetractionProgram.run = xs := by
    induction xs with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [hscalar nodes, hscalar samples, hret]

/-- The physical row-major two-pass machine. It is total even when
row lengths or node lengths disagree: missing samples are zero-filled
by the one-variable client and extra samples are ignored. -/
noncomputable def bivariateRationalGridEvalOneProgram :
    Program BivariateRationalGridInput ℚ
      bivariateRationalGridInputEncoding Q_graphMatrixBivariateRationalGridRecoveryProgram := by
  let rightAndGrid :=
    projectSecond Row_graphMatrixBivariateRationalGridRecoveryProgram (prodBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram Grid)
  let leftNodes :=
    projectFirst Row_graphMatrixBivariateRationalGridRecoveryProgram (prodBitEncoding Row_graphMatrixBivariateRationalGridRecoveryProgram Grid)
  let rowResults :=
    (retainedWordRow rationalGridEvalOneProgram).comp rightAndGrid
  exact rationalGridEvalOneProgram.comp
    (leftNodes.fanout rowResults)

/-- The bivariate program applies the one-variable evaluate-at-one program on `rightNodes` to each
    row, then applies it on `leftNodes` to the resulting column. -/
@[simp] theorem bivariateRationalGridEvalOneProgram_run
    (leftNodes rightNodes : List ℚ)
    (rows : List (List ℚ)) :
    bivariateRationalGridEvalOneProgram.run
        (leftNodes, rightNodes, rows) =
      rationalGridEvalOneProgram.run
        (leftNodes,
          rows.map fun row =>
            rationalGridEvalOneProgram.run (rightNodes, row)) := by
  simp [bivariateRationalGridEvalOneProgram,
    retainedWordRow_run]

end SymPlGH.Problem.GraphMatrix
