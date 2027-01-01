module

public import SymPlGH.Problem.Medial.MedialIsingSparseProduct
public import SymPlGH.Problem.Medial.MedialIsingNumericValue
public import SymPlGH.Problem.Degree.DegreeWeighted
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.GeometricPowerFromFrames
public import SymPlGH.Statement.FieldNaturalCastProgram
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Source-paid evaluator at Ising weight square one

The graph-code vertex count is unary. Its physical frames pay for a
list of that many markers and a binary natural `2^vertices`. The
fixed-presentation natural cast prints the exact algebraic value.
The graph need not be planar.
-/

@[expose] public section

namespace SymPlGH.Medial

open PlanarCounting.Statement
open SymPlGH.GHStatement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge
open SymPlGH.Statement

abbrev U_medialIsingSquareOneProgram := SymPlGH.unaryNatBitEncoding
abbrev N_medialIsingSquareOneProgram := SymPlGH.natBitEncoding
abbrev NN_medialIsingSquareOneProgram := SymPlGH.prodBitEncoding N_medialIsingSquareOneProgram N_medialIsingSquareOneProgram
abbrev Row_medialIsingSquareOneProgram := SymPlGH.listBitEncoding NN_medialIsingSquareOneProgram
private abbrev GraphBits := SymPlGH.prodBitEncoding U_medialIsingSquareOneProgram Row_medialIsingSquareOneProgram

/-- Read the unary vertex count from the numeric Ising graph word. -/
noncomputable def numericIsingGraphVertexCountProgram :
    Program GraphCode ℕ isingGraphNumericEncoding U_medialIsingSquareOneProgram where
  run graph := graph.vertices
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.vertices, graph.edges))
      (function := GraphCode.vertices)
      (raw := (projectFirst U_medialIsingSquareOneProgram Row_medialIsingSquareOneProgram).outputSize)
    · intro graph; rfl
    · intro graph; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun graph : GraphCode =>
        (graph.vertices, graph.edges))
      (function := GraphCode.vertices)
      (raw := (projectFirst U_medialIsingSquareOneProgram Row_medialIsingSquareOneProgram).polytime)
    · intro graph; rfl
    · intro graph; rfl

/-- The vertex count program returns the number of vertices of a graph code. -/
@[simp] theorem numericIsingGraphVertexCountProgram_run
    (graph : GraphCode) :
    numericIsingGraphVertexCountProgram.run graph =
      graph.vertices := rfl

/-- The source-paid natural value `2^vertices`, in binary. -/
noncomputable def numericIsingGraphPowerOfTwoProgram :
    Program GraphCode ℕ isingGraphNumericEncoding N_medialIsingSquareOneProgram :=
  geometricPowerFromFramedLength.comp
    (unaryRange.comp numericIsingGraphVertexCountProgram)

/-- Running `numericIsingGraphPowerOfTwoProgram` on `graph` returns `2 ^ graph.vertices`. -/
@[simp] theorem numericIsingGraphPowerOfTwoProgram_run
    (graph : GraphCode) :
    numericIsingGraphPowerOfTwoProgram.run graph =
      2 ^ graph.vertices := by
  simp [numericIsingGraphPowerOfTwoProgram]

/-- Write the exact square-one Ising value in the fixed field's
public coordinate encoding. -/
noncomputable def numericIsingSquareOneFieldProgram
    (field : ExactFieldPresentation) :
    Program GraphCode field.K isingGraphNumericEncoding
      (valueBitEncoding field.toValueCodecPresentation) :=
  ((presentation_value_encoding_adapters
      field.toValueCodecPresentation).toStatementProgram.comp
    field.toValueCodecPresentation.naturalCastProgram).comp
      numericIsingGraphPowerOfTwoProgram

/-- Running `numericIsingSquareOneFieldProgram` on `graph` returns `(2 : field.K) ^
    graph.vertices`. -/
@[simp] theorem numericIsingSquareOneFieldProgram_run
    (field : ExactFieldPresentation) (graph : GraphCode) :
    (numericIsingSquareOneFieldProgram field).run graph =
      (2 : field.K) ^ graph.vertices := by
  change ((numericIsingGraphPowerOfTwoProgram.run graph : ℕ) :
    field.K) = (2 : field.K) ^ graph.vertices
  rw [numericIsingGraphPowerOfTwoProgram_run]
  norm_cast

end SymPlGH.Medial
