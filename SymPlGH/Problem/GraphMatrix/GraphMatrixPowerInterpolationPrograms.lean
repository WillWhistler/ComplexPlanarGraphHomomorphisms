module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerPolynomial
public import SymPlGH.Problem.GraphMatrix.GraphMatrixProductFiberMomentCorrect
public import Mathlib.LinearAlgebra.Lagrange
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetSourceNodesProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixParallelEdgeQueryRowProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetCenterRecoveryProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixFullSupportTwoStateResponseSize
public import SymPlGH.Complexity.Structured.Constant

/-!
# Source-paid exponent-polynomial interpolation programs

For a fixed natural exponent table, a checked graph's physical edge
row pays for every sample through the degree bound `m * max(E)`.
The parallel-edge writer, rational node writer and Lagrange
coefficient machine are composed without changing their bit model.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPowerInterpolationPrograms.N := natBitEncoding
open GraphMatrixPowerInterpolationPrograms
abbrev GraphMatrixPowerInterpolationPrograms.U := unaryNatBitEncoding
abbrev GraphMatrixPowerInterpolationPrograms.NR := listBitEncoding N
abbrev Q_graphMatrixPowerInterpolationPrograms := ratBitEncoding
abbrev GraphMatrixPowerInterpolationPrograms.QR := listBitEncoding Q_graphMatrixPowerInterpolationPrograms
abbrev I_graphMatrixPowerInterpolationPrograms := prodBitEncoding bitEncoding NR

/-- Repeat the source edges a fixed number of times to produce a
physical edge row of length `m * max(E)`. This row is used only to
obtain the copy schedule and interpolation nodes. -/
noncomputable def exponentGraphPaddingProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code Code bitEncoding bitEncoding :=
  parallelEdgeQueryProgram.comp
    ((Program.identity bitEncoding).fanout
      (constant bitEncoding U (exponentTableMax E)))

/-- The padding program pads the exponent graph. -/
@[simp] theorem exponentGraphPaddingProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentGraphPaddingProgram E).run source =
      fullSupportParallelEdgeCode source (exponentTableMax E) := by
  simp [exponentGraphPaddingProgram]

/-- Source-paid rational nodes `2^0, ..., 2^(m*max(E))`. -/
noncomputable def exponentGraphNodeRowProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code (List ℚ) bitEncoding QR :=
  independentSetCenterNodeRowProgram.comp
    (exponentGraphPaddingProgram E)

/-- The node row program writes the interpolation nodes. -/
@[simp] theorem exponentGraphNodeRowProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentGraphNodeRowProgram E).run source =
      (List.range
        ((edgesOfCode source).length * exponentTableMax E + 1)).map
          fun index => (2 : ℚ) ^ index := by
  simp [exponentGraphNodeRowProgram,
    independentSetCenterNodeRowProgram_run,
    exponentGraphPaddingProgram_run,
    fullSupportParallelEdgeCode, ofEdges,
    parallelEdgeCopies_length, edgesOfCode_length]

/-- The source-paid unary schedule for the complete sample row. -/
noncomputable def exponentGraphCopyScheduleProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code (List ℕ) bitEncoding (listBitEncoding U) :=
  independentSetBISCenterCopyScheduleProgram.comp
    (exponentGraphPaddingProgram E)

/-- The copy schedule lists all copy counts up to the number of edges times the maximal exponent. -/
@[simp] theorem exponentGraphCopyScheduleProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentGraphCopyScheduleProgram E).run source =
      List.range
        ((edgesOfCode source).length * exponentTableMax E + 1) := by
  simp [exponentGraphCopyScheduleProgram,
    exponentGraphPaddingProgram_run,
    fullSupportParallelEdgeCode, ofEdges,
    parallelEdgeCopies_length, edgesOfCode_length]

/-- Print the original source graph with each edge copied at every
copy count in the source-paid schedule. -/
noncomputable def exponentGraphQueryRowProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program Code (List Code) bitEncoding
      (listBitEncoding bitEncoding) :=
  (retainedWordRow parallelEdgeQueryProgram).comp
    ((Program.identity bitEncoding).fanout
      (exponentGraphCopyScheduleProgram E))

/-- The exponent query row program writes the power queries of the source graph. -/
@[simp] theorem exponentGraphQueryRowProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) :
    (exponentGraphQueryRowProgram E).run source =
      List.ofFn (fun index : Fin
        ((edgesOfCode source).length * exponentTableMax E + 1) =>
          fullSupportParallelEdgeCode source index.val) := by
  simp only [exponentGraphQueryRowProgram,
    Program.comp_run, Program.fanout_run, Program.identity_run,
    retainedWordRow_run, exponentGraphCopyScheduleProgram_run,
    parallelEdgeQueryProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

/-- Read the constant coefficient from the exact natural oracle
answer row. The program is total on every answer row. -/
noncomputable def exponentGraphConstantRecoveryProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (Code × List ℕ) ℕ I_graphMatrixPowerInterpolationPrograms N := by
  let source := projectFirst bitEncoding NR
  let answers := projectSecond bitEncoding NR
  let nodes := (exponentGraphNodeRowProgram E).comp source
  let samples := (mapFramedList naturalToRational).comp answers
  let index := constant I_graphMatrixPowerInterpolationPrograms N 0
  exact rationalNumeratorToNatural.comp
    (rationalLagrangeCoefficientProgram.comp
      (index.fanout (nodes.fanout samples)))

/-- The constant recovery program recovers the constant term. -/
@[simp] theorem exponentGraphConstantRecoveryProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : Code) (answers : List ℕ) :
    (exponentGraphConstantRecoveryProgram E).run
      (source, answers) =
        (rationalLagrangeCoefficientProgram.run
          (0, ((exponentGraphNodeRowProgram E).run source,
            answers.map naturalToRational.run))).num.toNat := by
  simp [exponentGraphConstantRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
