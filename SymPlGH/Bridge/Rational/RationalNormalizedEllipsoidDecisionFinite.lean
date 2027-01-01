module

public import SymPlGH.Complexity.Structured.RationalNormalizedEllipsoidDecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidFourBallInitialPacketProgram
public import SymPlGH.Bridge.Rational.RationalEllipsoidFourBallSourceCapFinite
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SymPlGH.Complexity.Structured.RationalEllipsoidCentralStepProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Complexity.Structured.RationalMatrixRankOneProgram
public import SymPlGH.Complexity.Structured.RationalDyadicFloorProgram
public import Mathlib.Data.Rat.Floor
public import SymPlGH.Complexity.Structured.RationalDyadicMatrixFloorProgram
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtArgumentProgram
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import SymPlGH.Complexity.Structured.RationalDyadicSqrtProgram
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import SymPlGH.Complexity.Structured.RationalEllipsoidGuardedStepProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidOuterPrecisionProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidScheduledStepProgram
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleFeasibilityProgram
public import SymPlGH.Bridge.Rational.RationalEllipsoidAdaptiveOracleSourceCapFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedFullInequalitySourceFinite
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Complexity.Structured.RationalListSum
public import Mathlib.Topology.Order.Real
public import SymPlGH.Complexity.Structured.RationalSqrtContainmentPrecisionProgram
public import Mathlib.Algebra.Order.Star.Real
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleCappedFoldProgram
public import SymPlGH.Complexity.Structured.RationalEllipsoidAdaptiveOracleStepProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityInfinityCentralOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityInfinityProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedFullInequalityOracleProgram
public import SymPlGH.Complexity.Structured.RationalPrintedInequalityOracleProgram
public import SymPlGH.Complexity.Structured.RationalCenteredCutProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedEllipsoidClockRawFinite

/-!
# Exact finite correctness of the physical normalized LP machine

The machine accepts rational equality rows, right-hand sides, and
one physical marker per variable. The constructor prints its 4·I
initial packet. The clock length is charged to the source encoding,
and the Boolean adaptive run decides exact normalized feasibility
in dimensions at least two.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 8192

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

private abbrev QL := listBitEncoding ratBitEncoding
private abbrev QLL := listBitEncoding QL
private abbrev UL := listBitEncoding unitBitEncoding
private abbrev SourceEncoding :=
  prodBitEncoding
    (prodBitEncoding QLL QL)
    (prodBitEncoding QLL UL)

end SymPlGH.Bridge
