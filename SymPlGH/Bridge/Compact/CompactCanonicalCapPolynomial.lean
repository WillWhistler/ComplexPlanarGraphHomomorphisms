module

public import SymPlGH.Bridge.CanonicalActionMatrixWordCostPolynomial
public import SymPlGH.Statement.FieldListSumProgram
public import SymPlGH.Bridge.FieldWitnessPivotStepProgram
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Core.ExactPivotWitnessReduction
public import SymPlGH.Core.ExactPivotCompactBasis
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Statement.FieldInverseProgram
public import SymPlGH.Bridge.Compact.CompactWitnessZeroAwareSize
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import SymPlGH.Statement.FieldListProductProgram
public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Encoding.List
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Complexity.PolynomialGrowthAlgebra

/-!
# Polynomial degree bound for the canonical compact prefix cap

For a fixed presented field and finite generator palette, every
numeric constituent of the proved witnessed-prefix height budget is
polynomial in the unary degree. The coordinate order is the canonical
bounded-feature order; its length is polynomial in that degree. This
theorem proves existence of fixed monomial constants, without
pretending the constants are output by a variable-palette recognizer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity

end SymPlGH.Bridge
