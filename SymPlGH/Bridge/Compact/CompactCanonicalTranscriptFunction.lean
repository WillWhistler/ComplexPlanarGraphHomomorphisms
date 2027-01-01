module

public import SymPlGH.Bridge.Compact.CompactCanonicalTranscript
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
/-!
# Field-level canonical compact transcript function

Certified pivot search defines the unique Boolean/packet entry at
each algebraic candidate state. Recursion over the supplied candidate
list gives a concrete transcript whose replay is exact. This is a
field-level definition; no fixed-presentation TM2 cost is claimed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq I] [DecidableEq A]
  [DecidableEq P.K]

/-- Exact Boolean branch and literal packet for one candidate. -/
def canonicalCompactStepEntry
    (feature : A → I → P.K) (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature) (candidate : A) :
    RawCompactTranscriptEntry A P.K :=
  match firstNonzeroCertified?
      (witnessedPivotReduce state.basis.rows
        (feature candidate)).1 coordinateOrder with
  | none => (false, (candidate, ((0, []), [])))
  | some pivot =>
      (true, compactAcceptedPacketRaw P feature coordinateOrder
        state candidate pivot.1 pivot.2)

/-- Canonical field-level transcript of a finite candidate list. -/
def canonicalCompactTranscript
    (feature : A → I → P.K) (coordinateOrder : List I)
    (state : CompactPivotSampleBasis feature) :
    List A → List (RawCompactTranscriptEntry A P.K)
  | [] => []
  | candidate :: rest =>
      canonicalCompactStepEntry P feature coordinateOrder
          state candidate ::
        canonicalCompactTranscript feature coordinateOrder
          (state.insert feature coordinateOrder candidate) rest

end SymPlGH.Bridge
