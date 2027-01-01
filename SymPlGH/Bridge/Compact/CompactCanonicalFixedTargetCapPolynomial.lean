module

public import SymPlGH.Bridge.Compact.CompactCanonicalCapPolynomial
public import SymPlGH.Core.ExactPivotOptionRelabel
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.FieldPivotRowFoldScalarEnvelope
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Bridge.FixedTargetSelectedWitnessSize
public import SymPlGH.Bridge.TestedFeatureSquarePadding
public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Core.ExactPivotWitnessReduction
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Encoding.List
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.Compact.CompactWitnessZeroAwareSize
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Statement.FieldListSumProgram
/-!
# Polynomial unary-degree bound for the fixed-target cap

For a fixed exact field, finite generator matrices, and fixed target
matrix, every constituent of the complete witnessed-prefix state
budget is polynomial in unary monomial degree. This includes the
augmented tested square, pivot division, raw scalar weights, sample
labels, and the quadratic raw-list length. The result is an existence
theorem for compile-time monomial constants; it does not inspect a
variable-length field presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

end SymPlGH.Bridge
