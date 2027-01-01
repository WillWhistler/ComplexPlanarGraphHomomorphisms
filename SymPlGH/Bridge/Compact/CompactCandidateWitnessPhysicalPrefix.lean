module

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

public import SymPlGH.Bridge.FieldPivotRowFoldScalarEnvelope
public import SymPlGH.Complexity.TM2.ThreadedListFold.Bounds
/-!
# The physical witnessed fold has the certified prefix states

The numeric stored-row list is a map of the algebraic witnessed rows.
Taking a physical prefix therefore takes the same algebraic row
prefix. The standard field pivot client computes exactly the
algebraic witnessed state at that prefix, so the complete source
budget applies to every actual physical machine state.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.TM2ThreadedListFold

end SymPlGH.Bridge
