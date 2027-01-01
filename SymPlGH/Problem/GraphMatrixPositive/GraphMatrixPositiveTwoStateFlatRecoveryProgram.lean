module

public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateFlatReshape
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateGridNormalizationProgram
public import SymPlGH.Problem.GraphMatrixPositive.GraphMatrixPositiveTwoStateNodeRows
public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoStageCoefficientGridProgram
public import SymPlGH.Complexity.Structured.RationalNaturalCast
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed recovery from a flat positive two-state answer row

The input is a checked graph and a framed flat list of natural oracle
answers. The program prints the interpolation nodes from the source,
splits the answer list into the source-paid rectangular grid, divides
each answer by the fixed matrix baseline, extracts the two-stage
coefficient, and reads its natural value. It is total on arbitrary
answer lists. The fixed Boolean selects the degree-leaf or hub baseline.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPositiveTwoStateFlatRecoveryProgram.N := natBitEncoding
open GraphMatrixPositiveTwoStateFlatRecoveryProgram
abbrev GraphMatrixPositiveTwoStateFlatRecoveryProgram.NR := listBitEncoding N
abbrev Q_graphMatrixPositiveTwoStateFlatRecoveryProgram := ratBitEncoding
abbrev GraphMatrixPositiveTwoStateFlatRecoveryProgram.QR := listBitEncoding Q_graphMatrixPositiveTwoStateFlatRecoveryProgram
abbrev GraphMatrixPositiveTwoStateFlatRecoveryProgram.QG := listBitEncoding QR

/-- A checked graph paired with a flat row-major natural answer list. -/
abbrev PositiveTwoStateFlatRecoveryInput := Code × List ℕ

/-- The bit encoding of `PositiveTwoStateFlatRecoveryInput`, as pairs of `bitEncoding` and `NR`. -/
abbrev positiveTwoStateFlatRecoveryInputEncoding :
    BitEncoding PositiveTwoStateFlatRecoveryInput :=
  prodBitEncoding bitEncoding NR

/-- A standard-TM2 recovery machine shared by the degree-leaf and hub
charts. The rational interpolation bases and correction ratio are
fixed when the program is built. -/
noncomputable def positiveTwoStateFlatRecoveryProgram
    (a b c : ℕ) (hub : Bool) (x y theta : ℚ) :
    Program PositiveTwoStateFlatRecoveryInput ℕ
      positiveTwoStateFlatRecoveryInputEncoding N := by
  let source := projectFirst bitEncoding NR
  let nodes := (positiveTwoStateNodeRowsProgram x y).comp source
  let normalized :=
    (positiveTwoStateNaturalGridNormalizationProgram a b c hub).comp
      positiveTwoStateNaturalFlatReshapeProgram
  let interpolationInput :=
    (associateRightProduct QR QR QG).comp
      (nodes.fanout normalized)
  exact rationalNumeratorToNatural.comp
    ((twoStageCoefficientGridProgram theta).comp interpolationInput)

/-- The flat recovery program reshapes the answers into the grid, normalizes them, solves the
    two-stage coefficient grid at the node rows, and returns the numerator as a natural number. -/
@[simp] theorem positiveTwoStateFlatRecoveryProgram_run
    (a b c : ℕ) (hub : Bool) (x y theta : ℚ)
    (source : Code) (answers : List ℕ) :
    (positiveTwoStateFlatRecoveryProgram a b c hub x y theta).run
        (source, answers) =
      rationalNumeratorToNatural.run
        ((twoStageCoefficientGridProgram theta).run
          (((positiveTwoStateNodeRowsProgram x y).run source).1,
           ((positiveTwoStateNodeRowsProgram x y).run source).2,
           (positiveTwoStateNaturalGridNormalizationProgram
             a b c hub).run
               (positiveTwoStateNaturalFlatReshapeProgram.run
                 (source, answers)))) := by
  simp [positiveTwoStateFlatRecoveryProgram]

end SymPlGH.Problem.GraphMatrix
