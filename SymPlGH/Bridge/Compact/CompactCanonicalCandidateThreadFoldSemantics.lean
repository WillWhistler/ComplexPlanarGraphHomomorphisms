module

public import SymPlGH.Bridge.Compact.CompactCanonicalCandidateThreadProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
/-!
# Exact prefix semantics for a physical candidate thread

This module gives the induction principle needed for an adaptive
compact round. Every candidate step is checked at the actual prefix
state, and the append-only transcript is compared with the canonical
field-level transcript. This concerns the semantic fold; a standard
TM2 whole-list fold additionally requires a uniform intermediate
state-size certificate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

/-- The expected raw compact state and literal canonical transcript
after a displayed candidate prefix. -/
def canonicalCompactThreadAt
    {d : ℕ} (P : Presentation d)
    {I A : Type} [DecidableEq I] [DecidableEq (List A)]
    [DecidableEq P.K]
    (degree : ℕ)
    (feature : List A → I → P.K)
    (coordinateOrder : List I)
    (prior : CompactPivotSampleBasis feature)
    (before : List (List A)) :
    RawCompactCandidateThreadState A P.K :=
  (degree,
    (compactAcceptedStateRaw P feature coordinateOrder
      (prior.insertMany feature coordinateOrder before),
     canonicalCompactTranscript P feature coordinateOrder
       prior before))

/-- Its empty prefix is the initial raw state and empty transcript. -/
@[simp] theorem canonicalCompactThreadAt_nil
    {d : ℕ} (P : Presentation d)
    {I A : Type} [DecidableEq I] [DecidableEq (List A)]
    [DecidableEq P.K]
    (degree : ℕ)
    (feature : List A → I → P.K)
    (coordinateOrder : List I)
    (prior : CompactPivotSampleBasis feature) :
    canonicalCompactThreadAt P degree feature coordinateOrder
      prior [] =
      (degree,
       (compactAcceptedStateRaw P feature coordinateOrder prior,
        [])) := by
  rfl

end SymPlGH.Bridge
