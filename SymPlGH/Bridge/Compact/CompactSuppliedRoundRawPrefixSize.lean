module

public import SymPlGH.Bridge.Compact.CompactWitnessZeroAwareSize
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Bridge.Compact.CompactTranscriptReplayProgram
public import SymPlGH.Encoding.List
public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
public import SymPlGH.Bridge.Compact.CompactTranscriptReplaySemantics
public import SymPlGH.Bridge.Compact.CompactSuppliedReplayInputBudget
/-!
# Raw compact state size at every actual round prefix

The exact standard-TM2 transcript replay maps the prior raw state
and the canonical prefix transcript to the updated raw state. The
prefix transcript already has a uniform source budget. The replay
program's global output polynomial therefore bounds every prefix
raw state, including the final prefix, charged to the prior raw word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

end SymPlGH.Bridge
