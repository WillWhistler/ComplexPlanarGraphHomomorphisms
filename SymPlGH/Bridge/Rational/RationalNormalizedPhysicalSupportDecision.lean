module

public import SymPlGH.Bridge.Rational.RationalNormalizedAllDimensionDecisionFinite
public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateShiftProgram
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Complexity.Structured.RationalNormalizedJoinedInputGapProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedInputGapProgram
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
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
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Bridge.Rational.RationalAugmentedRowsFinite
public import SymPlGH.Complexity.Structured.RationalSourceGapProgram
/-!
# Costed physical coordinate-support query

One standard-TM2 program computes the source-relative threshold from
the complete unit-augmented normalized rational system, shifts the
original right-hand side at a requested physical column, and invokes
the all-dimension normalized feasibility decision. The finite theorem
identifies its Boolean result with semantic maximal-support membership
when the physical source and column index are valid.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical BigOperators

abbrev Q_rationalNormalizedPhysicalSupportDecision := ratBitEncoding
abbrev QL_rationalNormalizedPhysicalSupportDecision := listBitEncoding Q_rationalNormalizedPhysicalSupportDecision
abbrev QLL_rationalNormalizedPhysicalSupportDecision := listBitEncoding QL_rationalNormalizedPhysicalSupportDecision
abbrev UL_rationalNormalizedPhysicalSupportDecision := listBitEncoding unitBitEncoding
abbrev N_rationalNormalizedPhysicalSupportDecision := natBitEncoding
abbrev System_rationalNormalizedPhysicalSupportDecision := prodBitEncoding QLL_rationalNormalizedPhysicalSupportDecision QL_rationalNormalizedPhysicalSupportDecision
abbrev Raw_rationalNormalizedPhysicalSupportDecision := prodBitEncoding System_rationalNormalizedPhysicalSupportDecision UL_rationalNormalizedPhysicalSupportDecision
abbrev Input_rationalNormalizedPhysicalSupportDecision := prodBitEncoding Raw_rationalNormalizedPhysicalSupportDecision N_rationalNormalizedPhysicalSupportDecision

/-- Print the canonical source gap, shift one coordinate, and decide
the resulting normalized system. The source rows and variable markers
are physical framed inputs; the column is a binary natural number. -/
noncomputable def rationalNormalizedPhysicalSupportDecisionProgram :
    Program ((((List (List ℚ) × List ℚ) × List Unit) × ℕ))
      Bool Input_rationalNormalizedPhysicalSupportDecision boolBitEncoding := by
  let raw := projectFirst Raw_rationalNormalizedPhysicalSupportDecision N_rationalNormalizedPhysicalSupportDecision
  let index := projectSecond Raw_rationalNormalizedPhysicalSupportDecision N_rationalNormalizedPhysicalSupportDecision
  let system := (projectFirst System_rationalNormalizedPhysicalSupportDecision UL_rationalNormalizedPhysicalSupportDecision).comp raw
  let markers := (projectSecond System_rationalNormalizedPhysicalSupportDecision UL_rationalNormalizedPhysicalSupportDecision).comp raw
  let emptyRows := constant Input_rationalNormalizedPhysicalSupportDecision QLL_rationalNormalizedPhysicalSupportDecision []
  let gap := rationalNormalizedJoinedGapProgram.comp
    (system.fanout (emptyRows.fanout markers))
  let shifted := rationalNormalizedCoordinateShiftProgram.comp
    (system.fanout (index.fanout gap))
  exact rationalNormalizedAllDimensionDecisionProgram.comp
    (shifted.fanout markers)

/-- The support decision program decides whether a coordinate can be positive. -/
@[simp] theorem rationalNormalizedPhysicalSupportDecisionProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ)
    (markers : List Unit) (index : ℕ) :
    rationalNormalizedPhysicalSupportDecisionProgram.run
      (((rows, rhs), markers), index) =
    rationalNormalizedAllDimensionDecisionProgram.run
      (rationalNormalizedCoordinateShiftProgram.run
        ((rows, rhs), (index,
          rationalNormalizedJoinedGapProgram.run
            ((rows, rhs), ([], markers)))),
        markers) := by
  simp [rationalNormalizedPhysicalSupportDecisionProgram]

end SymPlGH.Bridge
