module

public import SymPlGH.Core.Finite.FiniteNetworkPairComplexCup
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupMaximalSupportFromTrianglesProgram
public import SymPlGH.Bridge.Rational.RationalNetworkBasicLPCompactCupMaximalSupportProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedMaximalSupportWitnessProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalWitnessProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedAllDimensionDecisionFinite
public import SymPlGH.Bridge.Rational.RationalNormalizedPhysicalShiftedWitnessTableProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedCoordinateShiftProgram
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import SymPlGH.Core.Rational.RationalNormalizedUnitRow
public import SymPlGH.Bridge.Rational.RationalNormalizedShiftedWitnessAverageProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedUnshiftProgram
public import SymPlGH.Complexity.Structured.RationalExplicitSupportAverageProgram
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.Linarith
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
public import SymPlGH.Bridge.Rational.RationalSelectedColumnScatterFinite
public import SymPlGH.Bridge.Rational.RationalCupFinitePresentation
public import SymPlGH.Complexity.Structured.RationalRowsByColumnsProgram
public import SymPlGH.Bridge.Rational.RationalPairedCupNormalizedSourceProgram
public import SymPlGH.Complexity.Structured.RationalSourceGapProgram
public import SymPlGH.Core.Rational.RationalNormalizedSupportReduction
public import SymPlGH.Core.IntegerMatrixDeterminantBitBound
public import SymPlGH.Core.Rational.RationalAugmentedGlobalDenominator
public import SymPlGH.Complexity.Structured.RationalDivisionSize
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import SymPlGH.Core.Rational.RationalAugmentedMinorBitBound
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import SymPlGH.Bridge.Rational.RationalMatrixClearingTypedSource
public import SymPlGH.Complexity.Structured.RationalNormalizedLPWitnessProgram
public import SymPlGH.Complexity.Structured.RationalNormalizedGreedyDeletionFoldProgram
public import SymPlGH.Bridge.Rational.RationalNormalizedColumnDeletionFinite
public import Mathlib.Data.List.Range
public import SymPlGH.Bridge.Rational.RationalNormalizedSurvivorInflation
public import SymPlGH.Core.Rational.RationalNormalizedPhaseI
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Matrix.Mul
public import SymPlGH.Complexity.Structured.RationalListSum
public import SymPlGH.Core.Rational.RationalIndependentSystemUnique
public import SymPlGH.Complexity.Structured.RationalCoboundaryAugmentedSourceProgram
public import SymPlGH.Core.Finite.FiniteRationalAugmentedRows
/-!
# Exact cup LP result on a finite network flag complex

The physical triangle-packet machine is instantiated with the
numbered flag complex. Pooling and numbering identify its feasibility
and coordinate support with the native cup-null BLP predicate.
The finite BLP table and face-corner incidence remain supplied data.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open scoped Classical BigOperators

variable {v wires n labels corners : ℕ}

/-- The canonical physical triangle packet for the supplied finite
BLP and its numbered flag complex. The packet itself is semantic;
constructing it from a varying official network code requires a
separate source-paid printer. -/
noncomputable def finiteNetworkFlagCupInput
    (D : FiniteNetworkBasicLP v wires n labels)
    (I : FiniteNetworkCornerIncidence D corners) :=
  let K := I.numberedTriangleEdges D
  ((rationalNetworkBLPCompactInput D,
      ((finiteCoboundaryEdgeMarkers
          (e := Fintype.card
            (FiniteNetworkFlagEdge wires n labels corners)),
          finiteCoboundaryTriangleWord K),
        List.ofFn fun _ : Fin n => ())),
    List.ofFn fun triangle : Fin
        (Fintype.card (FiniteNetworkFlagTriangle D)) =>
      ((FiniteNetworkCornerIncidence.numberedVariableOf D triangle).val,
        FiniteNetworkCornerIncidence.numberedSign D triangle))

end SymPlGH.Bridge
