module

public import SymPlGH.Bridge.Compact.CompactTranscriptReplayProgram
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics

/-!
# Semantic authentication of a supplied compact transcript

The replay machine reads a supplied Boolean branch and accepted packet
for each tested candidate. This file states the exact per-prefix
authentication condition and proves that a transcript satisfying it
replays the algebraic compact insertion fold. It does not construct or
verify the transcript by a machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq I] [DecidableEq A]
  [DecidableEq P.K]

/-- A supplied transcript is authenticated at every prefix when
its packet label is the candidate and its single-entry raw update is
exactly the algebraic insertion. A rejected entry's packet is ignored
by the replay machine. -/
inductive CompactTranscriptAuthentic
    (feature : A → I → P.K) (coordinateOrder : List I) :
    CompactPivotSampleBasis feature → List A →
      List (RawCompactTranscriptEntry A P.K) → Prop where
  | nil (state : CompactPivotSampleBasis feature) :
      CompactTranscriptAuthentic feature coordinateOrder state [] []
  | cons (state : CompactPivotSampleBasis feature)
      (candidate : A) (candidates : List A)
      (entry : RawCompactTranscriptEntry A P.K)
      (entries : List (RawCompactTranscriptEntry A P.K))
      (hlabel : entry.2.1 = candidate)
      (hstep :
        rawCompactTranscriptReplay
            (compactAcceptedStateRaw P feature coordinateOrder
              state) [entry] =
          compactAcceptedStateRaw P feature coordinateOrder
            (state.insert feature coordinateOrder candidate))
      (htail : CompactTranscriptAuthentic feature coordinateOrder
        (state.insert feature coordinateOrder candidate)
          candidates entries) :
      CompactTranscriptAuthentic feature coordinateOrder state
        (candidate :: candidates) (entry :: entries)

end SymPlGH.Bridge
