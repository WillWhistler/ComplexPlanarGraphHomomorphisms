module

public import SymPlGH.Bridge.Compact.CompactWitnessZeroAwareSize
public import SymPlGH.Bridge.Finite.FinitePivotOrderCompletion
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.CoordinateOrderedPivotFoldCorrect
public import SymPlGH.Bridge.Compact.CompactActualPivotFoldPrefix
public import SymPlGH.Bridge.Compact.CompactGeneratedPivotFoldTime
public import SymPlGH.Bridge.PositiveWordTestedFeatureSquareSize
public import SymPlGH.Bridge.Compact.CompactTranscriptReplayProgram
public import SymPlGH.Encoding.List
public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
public import SymPlGH.Bridge.Compact.CompactTranscriptReplaySemantics
/-!
# Source-paid input for the standard compact replay TM2

The replay program receives the raw empty compact state and the
concrete canonical transcript. The previous theorem pays for every
transcript bit; the empty raw state has constant encoded size. Thus
the standard replay machine's complete input word has an explicit
source budget. This does not produce the transcript by a machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity

/-- The empty accepted state has encoded size `12`. -/
@[simp] theorem rawCompactAcceptedStateEncoding_empty_size
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    (rawCompactAcceptedStateEncoding
      aEncoding fieldEncoding).size
        (([], ([], [])) : RawCompactAcceptedState A K) =
      12 := by
  simp [rawCompactAcceptedStateEncoding,
    prodBitEncoding_size, listBitEncoding_size,
    listEncodingTokenCount]

variable {d : ℕ} (P : Presentation d)
  {X A : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [DecidableEq P.K]

end SymPlGH.Bridge
