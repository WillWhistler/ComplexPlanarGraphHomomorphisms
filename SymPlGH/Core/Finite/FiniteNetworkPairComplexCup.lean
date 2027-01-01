module

public import SymPlGH.Core.Finite.FiniteNetworkPairComplexNumbering
public import SymPlGH.Core.Finite.FiniteNetworkBasicLP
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
/-!
# Native and numbered network cup constraints

The numbered triangle packet used by the rational LP machine has the
same one-cocycles and signed cup pairings as the supplied finite flag
complex. This identifies the machine's raw cup-feasible predicate with
the native pair-complex predicate at the semantic level.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {v wires n labels corners : ℕ}

namespace FiniteNetworkCornerIncidence

variable (D : FiniteNetworkBasicLP v wires n labels)
variable (I : FiniteNetworkCornerIncidence D corners)

/-- The cup-null basic LP over the unnumbered labelled flag complex. -/
def NativeRawCupFeasible (weights : Fin n → ℚ) : Prop :=
  D.RawFeasible weights ∧
    ∀ c d : (I.triangleEdges D).oneCocycles,
      (I.triangleEdges D).cupPairing
        (signedChain D weights) c.1 d.1 = 0

end FiniteNetworkCornerIncidence

end SymPlGH.Core
