module

public import SymPlGH.Bridge.Compact.CompactTranscriptReplaySemantics
/-!
# Canonical supplied compact transcript

The canonical transcript records the exact certified pivot-search
branch at each prefix. A rejection carries a fixed empty packet;
an acceptance carries the exact normalized row packet. This makes
the packet fields inspectable for a costed producer, and it implies
the replay authentication condition.

The inductive relation is semantic. It is not a machine that
computes the transcript.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq I] [DecidableEq A]
  [DecidableEq P.K]

/-- The canonical transcript of inserting a list of candidates into a compact basis. -/
inductive CompactCanonicalTranscript
    (feature : A → I → P.K) (coordinateOrder : List I) :
    CompactPivotSampleBasis feature → List A →
      List (RawCompactTranscriptEntry A P.K) → Prop where
  | nil (state : CompactPivotSampleBasis feature) :
      CompactCanonicalTranscript feature coordinateOrder state [] []
  | reject (state : CompactPivotSampleBasis feature)
      (candidate : A) (candidates : List A)
      (entries : List (RawCompactTranscriptEntry A P.K))
      (hsearch :
        firstNonzeroCertified?
          (witnessedPivotReduce state.basis.rows
            (feature candidate)).1 coordinateOrder = none)
      (htail : CompactCanonicalTranscript feature coordinateOrder
        (state.insert feature coordinateOrder candidate)
          candidates entries) :
      CompactCanonicalTranscript feature coordinateOrder state
        (candidate :: candidates)
        ((false, (candidate, ((0, []), []))) :: entries)
  | accept (state : CompactPivotSampleBasis feature)
      (candidate : A) (candidates : List A)
      (entries : List (RawCompactTranscriptEntry A P.K))
      (pivot : {i : I //
        (witnessedPivotReduce state.basis.rows
          (feature candidate)).1 i ≠ 0})
      (hsearch :
        firstNonzeroCertified?
          (witnessedPivotReduce state.basis.rows
            (feature candidate)).1 coordinateOrder = some pivot)
      (htail : CompactCanonicalTranscript feature coordinateOrder
        (state.insert feature coordinateOrder candidate)
          candidates entries) :
      CompactCanonicalTranscript feature coordinateOrder state
        (candidate :: candidates)
        ((true, compactAcceptedPacketRaw P feature coordinateOrder
            state candidate pivot.1 pivot.2) :: entries)

end SymPlGH.Bridge
