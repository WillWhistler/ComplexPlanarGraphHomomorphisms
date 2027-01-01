module

public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidDeterminantPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalSqrtContainmentPrecisionProgram

/-!
# Fully source-paid rational central-cut step

The program computes the positive quadratic denominator, its
denominator-bit guard precision, and the outer precision schedule from
the same framed state. Only the cut normal and completed-cut markers
are supplied as control data.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalEllipsoidGuardedStepProgram.QL := listBitEncoding ratBitEncoding
open RationalEllipsoidGuardedStepProgram
abbrev RationalEllipsoidGuardedStepProgram.QLL := listBitEncoding QL
abbrev RationalEllipsoidGuardedStepProgram.UL := listBitEncoding unitBitEncoding
abbrev RationalEllipsoidGuardedStepProgram.Shape := prodBitEncoding QL QLL
abbrev RationalEllipsoidGuardedStepProgram.Control := prodBitEncoding QL UL
abbrev RationalEllipsoidGuardedStepProgram.Input := prodBitEncoding Shape Control

/-- One central-cut update with both precision lists computed from the
physical state and cut history. -/
noncomputable def rationalEllipsoidGuardedStepProgram :
    Program
      ((List ℚ × List (List ℚ)) ×
        (List ℚ × List Unit))
      (List ℚ × List (List ℚ))
      Input Shape := by
  let state := projectFirst Shape Control
  let control := projectSecond Shape Control
  let center := (projectFirst QL QLL).comp state
  let shape := (projectSecond QL QLL).comp state
  let normal := (projectFirst QL UL).comp control
  let completed := (projectSecond QL UL).comp control
  let quadratic :=
    rationalQuadraticFormProgram.comp
      (shape.fanout normal)
  let inner :=
    rationalSqrtContainmentPrecisionProgram.comp
      quadratic
  let outer :=
    rationalEllipsoidDeterminantPrecisionProgram.comp
      (center.fanout completed)
  let centralInput :=
    state.fanout
      (normal.fanout
        (inner.fanout outer))
  exact rationalEllipsoidCentralStepProgram.comp
    centralInput

/-- The guarded machine uses the quadratic value and both precision
lists computed from the same source. -/
theorem rationalEllipsoidGuardedStepProgram_run
    (center : List ℚ)
    (shape : List (List ℚ))
    (normal : List ℚ)
    (completed : List Unit) :
    rationalEllipsoidGuardedStepProgram.run
        ((center, shape),
          (normal, completed)) =
      rationalEllipsoidCentralStepProgram.run
        ((center, shape),
          (normal,
            (rationalSqrtContainmentPrecisionProgram.run
              (rationalQuadraticFormProgram.run
                (shape, normal)),
              rationalEllipsoidDeterminantPrecisionProgram.run
                (center, completed)))) := by
  simp [rationalEllipsoidGuardedStepProgram]

end SymPlGH.Complexity.Structured
