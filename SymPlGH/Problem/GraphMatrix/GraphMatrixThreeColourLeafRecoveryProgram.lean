module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetPowerTwoNodesProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixThreeColouringHardSource
public import SymPlGH.Statement.RationalScalarProgram
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Costed leaf-interpolation coefficient readout

The checked graph source's unary vertex count pays for a node row of
length `3n+1` and for the requested coefficient index `2n`. The
program casts an arbitrary framed natural-answer row to rational
samples, selects that coefficient, and prints it in the fixed exact
three-colouring presentation. It is total on arbitrary responses.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev N_graphMatrixThreeColourLeafRecoveryProgram := natBitEncoding
abbrev GraphMatrixThreeColourLeafRecoveryProgram.NR := listBitEncoding N_graphMatrixThreeColourLeafRecoveryProgram
open GraphMatrixThreeColourLeafRecoveryProgram
abbrev U_graphMatrixThreeColourLeafRecoveryProgram := unaryNatBitEncoding
abbrev GraphMatrixThreeColourLeafRecoveryProgram.E := listBitEncoding RawConstraint.bitEncoding
abbrev Q_graphMatrixThreeColourLeafRecoveryProgram := ratBitEncoding
abbrev GraphMatrixThreeColourLeafRecoveryProgram.QR := listBitEncoding Q_graphMatrixThreeColourLeafRecoveryProgram
abbrev GraphMatrixThreeColourLeafRecoveryProgram.Input := prodBitEncoding bitEncoding NR

/-- Read the declared graph vertex count in unary from the checked
source's exact physical word, retaining isolated vertices. -/
noncomputable def threeColourSourceVertexCountProgram :
    Program Code ℕ bitEncoding U_graphMatrixThreeColourLeafRecoveryProgram := by
  let raw : Program (ℕ × List RawConstraint) ℕ
      (prodBitEncoding U_graphMatrixThreeColourLeafRecoveryProgram E) U_graphMatrixThreeColourLeafRecoveryProgram := projectFirst U_graphMatrixThreeColourLeafRecoveryProgram E
  have hpoly : PolytimeComputable bitEncoding U_graphMatrixThreeColourLeafRecoveryProgram
      (fun source : Code => source.val.variableCount) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : Code => source.val.serialise)
      (function := fun source : Code => source.val.variableCount)
      (raw := raw.polytime)
    · intro source
      rfl
    · intro source
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- `threeColourSourceVertexCountProgram` returns the number of variables of the source. -/
@[simp] theorem threeColourSourceVertexCountProgram_run
    (source : Code) :
    threeColourSourceVertexCountProgram.run source =
      source.val.variableCount := rfl

/-- The number of one-hot choice vertices, paid in unary. -/
noncomputable def threeColourChoiceVertexCountProgram :
    Program Code ℕ bitEncoding U_graphMatrixThreeColourLeafRecoveryProgram :=
  mulUnary.comp
    ((constant bitEncoding U_graphMatrixThreeColourLeafRecoveryProgram 3).fanout
      threeColourSourceVertexCountProgram)

/-- The vertex count program computes the choice vertex count. -/
@[simp] theorem threeColourChoiceVertexCountProgram_run
    (source : Code) :
    threeColourChoiceVertexCountProgram.run source =
      3 * source.val.variableCount := by
  simp [threeColourChoiceVertexCountProgram]

/-- Print `1,2,...,2^(3n)` from the source-paid choice-vertex count. -/
noncomputable def threeColourLeafNodeRowProgram :
    Program Code (List ℚ) bitEncoding QR :=
  independentSetPowerTwoNodeRowProgram.comp
    threeColourChoiceVertexCountProgram

/-- The node row program writes the interpolation nodes. -/
@[simp] theorem threeColourLeafNodeRowProgram_run
    (source : Code) :
    threeColourLeafNodeRowProgram.run source =
      (List.range (3 * source.val.variableCount + 1)).map
        fun index => (2 : ℚ) ^ index := by
  simp [threeColourLeafNodeRowProgram]

/-- Binary coefficient index `2n`, obtained from a unary source-paid
double of the declared vertex count. -/
noncomputable def threeColourLeafCoefficientIndexProgram :
    Program Code ℕ bitEncoding N_graphMatrixThreeColourLeafRecoveryProgram :=
  unaryToBinary.comp
    (mulUnary.comp
      ((constant bitEncoding U_graphMatrixThreeColourLeafRecoveryProgram 2).fanout
        threeColourSourceVertexCountProgram))

/-- The coefficient index is twice the number of vertices. -/
@[simp] theorem threeColourLeafCoefficientIndexProgram_run
    (source : Code) :
    threeColourLeafCoefficientIndexProgram.run source =
      2 * source.val.variableCount := by
  simp [threeColourLeafCoefficientIndexProgram]

/-- Costed recovery of the specified rational coefficient from a
source and any framed row of natural oracle answers. -/
noncomputable def threeColourLeafRecoveryProgram :
    Program (Code × List ℕ) ℚ Input
      threeColouringPresentation.bitEncoding := by
  let source := projectFirst bitEncoding NR
  let answers := projectSecond bitEncoding NR
  let index := threeColourLeafCoefficientIndexProgram.comp source
  let nodes := threeColourLeafNodeRowProgram.comp source
  let samples := (mapFramedList naturalToRational).comp answers
  let coefficient := rationalLagrangeCoefficientProgram.comp
    (index.fanout (nodes.fanout samples))
  exact threeColouringPresentation.rationalScalarProgram.comp
    coefficient

/-- The leaf recovery program interpolates the answers at the power-of-two nodes and returns the
    coefficient of degree `2 n`, where `n` is the number of vertices. -/
@[simp] theorem threeColourLeafRecoveryProgram_run
    (source : Code) (answers : List ℕ) :
    threeColourLeafRecoveryProgram.run (source, answers) =
      threeColouringPresentation.rationalScalarProgram.run
        (rationalLagrangeCoefficientProgram.run
          (2 * source.val.variableCount,
            (threeColourLeafNodeRowProgram.run source,
             answers.map naturalToRational.run))) := by
  simp only [threeColourLeafRecoveryProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    threeColourLeafCoefficientIndexProgram_run, mapFramedList_run]
  rfl

end SymPlGH.Problem.GraphMatrix
