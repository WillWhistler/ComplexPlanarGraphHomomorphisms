module

public import SymPlGH.Bridge.Compact.CompactReducedCandidateStepProgram

/-!
# Exact value of the costed post-fold compact candidate step

The machine scans the supplied remainder, normalizes its raw
weighted-label list, and emits the canonical accepted or rejected
packet while updating the raw compact state only on acceptance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The reduced candidate step program computes the reduced candidate step. -/
@[simp] theorem rawCompactReducedCandidateStepProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (aEncoding : BitEncoding A)
    (state : RawCompactAcceptedState A P.K)
    (candidate : A) (remainder : List P.K)
    (rawWeights : List (A × P.K)) :
    let pivot := P.fieldFirstNonzeroIndexProgram.run remainder
    let accepted := decide (pivot < remainder.length)
    let normalized :=
      (fieldNormalizedRemainderWitnessProgram P aEncoding).run
        (state.1, (candidate, rawWeights))
    let packet : RawCompactAcceptedPacket A P.K :=
      (candidate, ((pivot, remainder), normalized))
    (rawCompactReducedCandidateStepProgram P aEncoding).run
        (state, (candidate, (remainder, rawWeights))) =
      (if accepted then
          (rawCompactAcceptedAppendProgram aEncoding
            P.bitEncoding).run (state, packet)
        else state,
       (accepted,
        if accepted then packet
        else (candidate, ((0, []), [])))) := by
  rfl

end SymPlGH.Bridge
