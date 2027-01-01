module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixIndependentSetSourceNodesProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRationalLagrangeCoefficientProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RationalNaturalCast

/-!
# Costed center-interpolation readout

The input is a checked graph source and an arbitrary framed row of
natural oracle answers. The source edge frames determine the rational
nodes `2^k`. The program casts the answers to rationals, selects the
constant coefficient, and reads its natural numerator. It is total on
every answer row; exactness requires the row of official center-query
values and is proved separately.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixIndependentSetCenterRecoveryProgram.N := natBitEncoding
open GraphMatrixIndependentSetCenterRecoveryProgram
abbrev GraphMatrixIndependentSetCenterRecoveryProgram.NR := listBitEncoding N
private abbrev Q := ratBitEncoding
private abbrev QR := listBitEncoding Q
abbrev I_graphMatrixIndependentSetCenterRecoveryProgram := prodBitEncoding bitEncoding NR

/-- Source-plus-flat-natural-answer recovery for the degree-two-center
interpolation. -/
noncomputable def independentSetCenterRecoveryProgram :
    Program (Code × List ℕ) ℕ I_graphMatrixIndependentSetCenterRecoveryProgram N := by
  let source := projectFirst bitEncoding NR
  let answers := projectSecond bitEncoding NR
  let nodes := independentSetCenterNodeRowProgram.comp source
  let samples := (mapFramedList naturalToRational).comp answers
  let index := constant I_graphMatrixIndependentSetCenterRecoveryProgram N 0
  let input := index.fanout (nodes.fanout samples)
  exact rationalNumeratorToNatural.comp
    (rationalLagrangeCoefficientProgram.comp input)

/-- The centre recovery program interpolates the answers at the power-of-two nodes and returns the
    constant coefficient as a natural number. -/
@[simp] theorem independentSetCenterRecoveryProgram_run
    (source : Code) (answers : List ℕ) :
    independentSetCenterRecoveryProgram.run (source, answers) =
      (rationalLagrangeCoefficientProgram.run
        (0, ((independentSetCenterNodeRowProgram.run source),
          answers.map naturalToRational.run))).num.toNat := by
  simp [independentSetCenterRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
