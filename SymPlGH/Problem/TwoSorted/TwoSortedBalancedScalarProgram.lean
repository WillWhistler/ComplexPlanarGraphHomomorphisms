module

public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedTotalRouting
public import SymPlGH.Problem.Planar.PlanarHomAnswerWriter
public import SymPlGH.Statement.FieldPowerProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Costed scalar recovery for fixed rooted vertex replacements

If every source vertex contributes the same nonzero exact-field scalar,
its total factor is a power with exponent equal to the sum of the two
source-paid unary vertex counts. The programs below compute that factor
and divide one oracle answer by it, using the fixed field's standard TM2
arithmetic and the public value encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge
open SymPlGH.Complexity.Structured

abbrev TwoSortedBalancedScalarProgram.VBits (F : ExactFieldPresentation) :=
  valueBitEncoding F.toValueCodecPresentation
open TwoSortedBalancedScalarProgram

/-- The sum of the two explicitly encoded shore counts. -/
def GraphCode.totalVertexCountProgram :
    Program GraphCode ℕ graphNumericEncoding unaryNatBitEncoding :=
  addUnary.comp
    (GraphCode.leftCountProgram.fanout GraphCode.rightCountProgram)

/-- The total vertex count program returns the number of left plus right vertices. -/
@[simp] theorem GraphCode.totalVertexCountProgram_run (graph : GraphCode) :
    GraphCode.totalVertexCountProgram.run graph =
      graph.leftVertices + graph.rightVertices := rfl

/-- One constant scalar raised to the total number of source vertices. -/
def balancedScalarProgram
    (F : ExactFieldPresentation) (scalar : F.K) :
    Program GraphCode F.K graphNumericEncoding (VBits F) := by
  let P := F.toValueCodecPresentation
  let base : Program GraphCode F.K graphNumericEncoding P.bitEncoding :=
    constant graphNumericEncoding P.bitEncoding scalar
  let markers := unaryMarkers.comp GraphCode.totalVertexCountProgram
  let internal := P.fieldPowerMarkersProgram.comp (base.fanout markers)
  exact (presentation_value_encoding_adapters P).toStatementProgram.comp internal

set_option backward.isDefEq.respectTransparency false in
/-- Running `balancedScalarProgram` on `graph` returns `scalar ^ (graph.leftVertices +
    graph.rightVertices)`. -/
@[simp] theorem balancedScalarProgram_run
    (F : ExactFieldPresentation) (scalar : F.K)
    (graph : GraphCode) :
    (balancedScalarProgram F scalar).run graph =
      scalar ^ (graph.leftVertices + graph.rightVertices) := by
  simp [balancedScalarProgram, Program.comp_run, Program.fanout_run,
    ValueEncodingAdapters.toStatementProgram,
    GraphCode.totalVertexCountProgram, unaryMarkers]
  convert
    (F.toValueCodecPresentation.fieldPowerMarkersProgram_run scalar
      (List.replicate (graph.leftVertices + graph.rightVertices) ())) using 1
  · rfl
  · simp

/-- Recover an exact source value from one scalar-multiplied oracle answer. -/
def balancedScalarRecoverProgram
    (F : ExactFieldPresentation) (scalar : F.K) :
    Program (GraphCode × F.K) F.K
      (prodBitEncoding graphNumericEncoding (VBits F))
      (VBits F) := by
  let source : Program (GraphCode × F.K) GraphCode
      (prodBitEncoding graphNumericEncoding (VBits F))
      graphNumericEncoding := projectFirst graphNumericEncoding (VBits F)
  let answer : Program (GraphCode × F.K) F.K
      (prodBitEncoding graphNumericEncoding (VBits F))
      (VBits F) := projectSecond graphNumericEncoding (VBits F)
  let factor := (balancedScalarProgram F scalar).comp source
  exact (bitizedFieldDivisionProgram F.toValueCodecPresentation).comp
    (answer.fanout factor)

set_option backward.isDefEq.respectTransparency false in
/-- Running `balancedScalarRecoverProgram` on `(graph, answer)` returns `answer / scalar ^
    (graph.leftVertices + graph.rightVertices)`. -/
@[simp] theorem balancedScalarRecoverProgram_run
    (F : ExactFieldPresentation) (scalar : F.K)
    (graph : GraphCode) (answer : F.K) :
    (balancedScalarRecoverProgram F scalar).run (graph, answer) =
      answer / scalar ^ (graph.leftVertices + graph.rightVertices) := by
  simp [balancedScalarRecoverProgram, Program.comp_run,
    Program.fanout_run, balancedScalarProgram_run]
  exact bitizedFieldDivisionProgram_run F.toValueCodecPresentation
    answer (scalar ^ (graph.leftVertices + graph.rightVertices))

end SymPlGH.TwoSorted
