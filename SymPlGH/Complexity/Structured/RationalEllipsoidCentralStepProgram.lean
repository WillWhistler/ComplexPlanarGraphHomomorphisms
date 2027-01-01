module

public import SymPlGH.Complexity.Structured.RationalMatrixRankOneProgram
public import SymPlGH.Complexity.Structured.RationalDyadicMatrixFloorProgram
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtProgram
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid central ellipsoid arithmetic step

The input carries a rational center and shape matrix, a cut normal,
and two physical precision lists. The first precision list pays for a
reciprocal square-root approximation; the second pays for final dyadic
coordinate rounding. The operation is total on arbitrary framed words.
Its geometric containment and iteration invariants require separate
hypotheses and proofs.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalEllipsoidCentralStepProgram.Q := ratBitEncoding
open RationalEllipsoidCentralStepProgram
abbrev RationalEllipsoidCentralStepProgram.QL := listBitEncoding Q
abbrev RationalEllipsoidCentralStepProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidCentralStepProgram.N := natBitEncoding
abbrev RationalEllipsoidCentralStepProgram.NL := listBitEncoding N
abbrev ShapeState := prodBitEncoding QL QLL
abbrev Precisions := prodBitEncoding NL NL
abbrev CutControl := prodBitEncoding QL Precisions
abbrev RationalEllipsoidCentralStepProgram.Input := prodBitEncoding ShapeState CutControl

/-- One finite-precision central-cut update, using the rational
inflation factor `(2n²+3)/(2n²)`. Its formulas are meaningful as the
published update when `n≥2`, the shape is positive definite, the cut
is nonzero, and the square-root precision gives a positive bracket. -/
noncomputable def rationalEllipsoidCentralStepProgram :
    Program
      ((List ℚ × List (List ℚ)) ×
        (List ℚ × (List ℕ × List ℕ)))
      (List ℚ × List (List ℚ))
      Input ShapeState := by
  let state := projectFirst ShapeState CutControl
  let control := projectSecond ShapeState CutControl
  let center := (projectFirst QL QLL).comp state
  let shape := (projectSecond QL QLL).comp state
  let normal := (projectFirst QL Precisions).comp control
  let precisions := (projectSecond QL Precisions).comp control
  let sqrtPrecision := (projectFirst NL NL).comp precisions
  let roundPrecision := (projectSecond NL NL).comp precisions
  let dimension := (lengthFramedList Q).comp center
  let dimensionQ := naturalToRational.comp dimension
  let one := constant Input Q 1
  let two := constant Input Q 2
  let three := constant Input Q 3
  let dimensionPlusOne := rationalAddition.comp
    (dimensionQ.fanout one)
  let dimensionSquare := rationalMultiplication.comp
    (dimensionQ.fanout dimensionQ)
  let twiceDimensionSquare := rationalMultiplication.comp
    (two.fanout dimensionSquare)
  let shapeFactor := rationalDivision.comp
    ((rationalAddition.comp
      (twiceDimensionSquare.fanout three)).fanout
      twiceDimensionSquare)
  let image := rationalMatrixVectorProgram.comp
    (shape.fanout normal)
  let quadratic := rationalDotProductProgram.comp
    (normal.fanout image)
  let reciprocal := rationalDyadicSqrtReciprocalProgram.comp
    (quadratic.fanout sqrtPrecision)
  let centerCoefficient := rationalNegation.comp
    (rationalDivision.comp
      (reciprocal.fanout dimensionPlusOne))
  let centerRaw := rationalListAxpyProgram.comp
    ((centerCoefficient.fanout image).fanout center)
  let centerRounded := rationalDyadicRowFloorProgram.comp
    (centerRaw.fanout roundPrecision)
  let outer := rationalOuterProductProgram.comp
    (image.fanout image)
  let shapeDenominator := rationalMultiplication.comp
    (dimensionPlusOne.fanout quadratic)
  let shapeCoefficient := rationalNegation.comp
    (rationalDivision.comp
      (two.fanout shapeDenominator))
  let shapeRaw := rationalMatrixAxpyProgram.comp
    ((shapeCoefficient.fanout outer).fanout shape)
  let shapeScaled := rationalMatrixScaleProgram.comp
    (shapeFactor.fanout shapeRaw)
  let shapeRounded := rationalDyadicMatrixFloorProgram.comp
    (shapeScaled.fanout roundPrecision)
  exact centerRounded.fanout shapeRounded

/-- The program's readout is the central-cut rank-one formula with
separate inner and outer physical precision lists. -/
theorem rationalEllipsoidCentralStepProgram_run
    (center : List ℚ) (shape : List (List ℚ))
    (normal : List ℚ)
    (sqrtPrecision roundPrecision : List ℕ) :
    let image := rationalMatrixVectorProgram.run
      (shape, normal)
    let quadratic := rationalDotProductProgram.run
      (normal, image)
    let reciprocal := rationalDyadicSqrtReciprocalProgram.run
      (quadratic, sqrtPrecision)
    let dimension : ℚ := center.length
    let factor : ℚ :=
      (2 * dimension ^ 2 + 3) /
        (2 * dimension ^ 2)
    rationalEllipsoidCentralStepProgram.run
        ((center, shape),
          (normal, (sqrtPrecision, roundPrecision))) =
      (rationalDyadicRowFloorProgram.run
        (rationalListAxpyProgram.run
          ((-(reciprocal / (dimension + 1)), image),
            center), roundPrecision),
       rationalDyadicMatrixFloorProgram.run
        (rationalMatrixScaleProgram.run
          (factor,
            rationalMatrixAxpyProgram.run
              ((-(2 / ((dimension + 1) * quadratic)),
                  rationalOuterProductProgram.run
                    (image, image)), shape)),
          roundPrecision)) := by
  simp only [rationalEllipsoidCentralStepProgram,
    Program.fanout_run, Program.comp_run,
    projectFirst_run, projectSecond_run,
    lengthFramedList_run, naturalToRational_run,
    rationalAddition_run, rationalMultiplication_run,
    rationalDivision_run, rationalNegation_run,
    constant_run]
  simp only [pow_two]

end SymPlGH.Complexity.Structured
