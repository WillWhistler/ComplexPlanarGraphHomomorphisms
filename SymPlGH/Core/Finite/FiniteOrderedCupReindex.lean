module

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
# Reindexing finite ordered cup data

Finite permutations of edge and triangle labels preserve the one-cocycle
equations and the rational cup pairing. This applies to the semantic and
physical numberings of a finite network flag complex.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators

variable {E E' T T' : Type*}
variable [Fintype E] [Fintype E'] [Fintype T] [Fintype T']

namespace FiniteOrderedTriangleEdges

/-- Transport ordered triangle incidence along finite bijections. -/
def reindex (K : FiniteOrderedTriangleEdges E T)
    (edge : E ≃ E') (triangle : T ≃ T') :
    FiniteOrderedTriangleEdges E' T' where
  edge01 t := edge (K.edge01 (triangle.symm t))
  edge12 t := edge (K.edge12 (triangle.symm t))
  edge02 t := edge (K.edge02 (triangle.symm t))

end FiniteOrderedTriangleEdges

namespace FiniteNetworkBasicLP

variable {v wires n labels edgeCount edgeCount' triangleCount triangleCount' : ℕ}

end FiniteNetworkBasicLP

end SymPlGH.Core
