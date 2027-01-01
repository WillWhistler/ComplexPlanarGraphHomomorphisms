module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawCupPacketFinite
public import SymPlGH.Bridge.Rational.RationalNetworkFlagCupSolverFinite
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupOneWitnessFromTrianglesProgram
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupWitnessSearchProgram
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupWitnessProgram
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupClearedProgram
public import SymPlGH.Bridge.Rational.RationalNetworkBLPRowAnnotationsFinite
public import SymPlGH.Complexity.Structured.RationalNetworkBLPSourceProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPMatrixProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPOccurrenceRowProgram
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
public import SymPlGH.Complexity.Structured.RationalNetworkBLPMarginalRowProgram
public import SymPlGH.Complexity.Structured.RationalNetworkBLPRHSProgram
public import SymPlGH.Bridge.Rational.RationalPairedCupIndexedNormalizedSourceProgram
public import SymPlGH.Complexity.Structured.RationalIndexedSignedChainColumnsProgram
public import SymPlGH.Bridge.Rational.RationalPairedCupPulledNormalizedSourceProgram
public import SymPlGH.Bridge.Rational.RationalPairedProjectionCupPulledRowsProgram
public import SymPlGH.Bridge.Rational.RationalPairedProjectionCupComputedRowsProgram
public import SymPlGH.Complexity.Structured.RationalPairedProjectionCupRowsProgram
public import SymPlGH.Complexity.Structured.RationalPairedPivotSelectedCoefficientRowsProgram
public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptHistoryFold
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptCanonicalSource
public import SymPlGH.Bridge.Rational.RationalPairedPivotTranscriptPrefixSourceCap
public import SymPlGH.Bridge.Rational.RationalPivotTranscriptFold
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedFold
public import SymPlGH.Complexity.Structured.RationalPairedPivotTranscriptStep
public import SymPlGH.Bridge.Rational.RationalGaussianOrderedCoefficientMinor
public import SymPlGH.Core.Rational.RationalEchelonFeasibility
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import SymPlGH.Core.Finite.FiniteOrderedCupPairing
public import SymPlGH.Bridge.Rational.RationalCoboundaryFinitePresentation
public import SymPlGH.Complexity.Structured.RationalKernelProjectionCupRowsProgram
public import SymPlGH.Complexity.Structured.RationalKernelProjectionColumnProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import SymPlGH.Bridge.Rational.RationalSelectedColumnScatterFinite
public import SymPlGH.Bridge.Rational.RationalCupFinitePresentation
public import SymPlGH.Complexity.Structured.RationalRowsByColumnsProgram
public import SymPlGH.Bridge.Rational.RationalPairedCupNormalizedSourceProgram
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Complexity.Structured.RationalSourceGapProgram
public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Linarith
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import SymPlGH.Bridge.Rational.RationalMatrixClearingTypedSource
public import SymPlGH.Complexity.Structured.RationalNormalizedLPWitnessProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedGreedyDeletionFoldProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedColumnDeletionFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedAllDimensionDecisionFinite
public import Mathlib.Tactic
public import Mathlib.Data.List.Range
public import SymPlGH.Bridge.Rational.RationalNormalizedSurvivorInflation
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalWitnessProgram
public import SymPlGH.Core.Rational.RationalIndependentSystemUnique
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupMaximalSupportProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedMaximalSupportWitnessProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalShiftedWitnessTableProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateShiftProgram
public import Mathlib.Data.Matrix.Basic
public import SymPlGH.Bridge.Rational.RationalNormalizedShiftedWitnessAverageProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedUnshiftProgram
public import SymPlGH.Complexity.Structured.RationalExplicitSupportAverageProgram
public import SymPlGH.Complexity.Structured.RationalCoboundaryAugmentedSourceProgram
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows
/-!
# One native cup point from a physical closed flag source

The raw packet printer feeds the direct one-witness triangle client.
The output is a pooled native point; it has no maximal-support claim.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 2048

open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {input : FiniteNetworkFlagRawInput}

/-- Costed composition of the physical flag cup packet printer and
the single feasible-point client. -/
noncomputable def finiteNetworkFlagRawOneCupSolverProgram :
    Program FiniteNetworkFlagRawInput (Option (List ℚ))
      finiteNetworkFlagRawInputEncoding
      (optionBitEncoding (listBitEncoding ratBitEncoding)) :=
  rationalNetworkBasicLPCompactCupOneWitnessFromTrianglesProgram.comp
    finiteNetworkFlagRawCupPacketProgram

/-- The one-cup solver program computes the one-cup solution. -/
@[simp] theorem finiteNetworkFlagRawOneCupSolverProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawOneCupSolverProgram.run input =
      rationalNetworkBasicLPCompactCupOneWitnessFromTrianglesProgram.run
        (finiteNetworkFlagRawCupPacketProgram.run input) := by
  simp only [finiteNetworkFlagRawOneCupSolverProgram,
    Program.comp_run]

end SymPlGH.Bridge
