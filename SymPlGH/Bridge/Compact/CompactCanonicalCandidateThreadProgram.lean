module

public import SymPlGH.Bridge.Compact.CompactCanonicalGeneratedCandidateProgram
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# A physical candidate-thread step for the adaptive compact builder

The thread carries unary degree, raw accepted state, and the literal
transcript accumulated so far. The standard-TM2 client computes one
candidate with the generated-source/feature machine and appends its
transcript entry. This is a single costed step. A whole-list fold
still requires an all-input intermediate-state envelope.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The candidate-thread state: a count, an accepted state and the remaining candidates. -/
abbrev RawCompactCandidateThreadState (A K : Type) :=
  ℕ × (RawCompactAcceptedState (List A) K ×
    List (RawCompactTranscriptEntry (List A) K))

/-- The bit encoding of `RawCompactCandidateThreadState A K`. -/
noncomputable def rawCompactCandidateThreadStateEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactCandidateThreadState A K) :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding
      (rawCompactAcceptedStateEncoding
        (listBitEncoding aEncoding) fieldEncoding)
      (listBitEncoding
        (rawCompactTranscriptEntryEncoding
          (listBitEncoding aEncoding) fieldEncoding)))

/-- One physical candidate-step client, retaining the source degree
and appending exactly one checked transcript entry. -/
noncomputable def canonicalCompactCandidateThreadProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (RawCompactCandidateThreadState A P.K × List A)
      (RawCompactCandidateThreadState A P.K)
      (prodBitEncoding
        (rawCompactCandidateThreadStateEncoding
          aEncoding P.bitEncoding)
        (listBitEncoding aEncoding))
      (rawCompactCandidateThreadStateEncoding
        aEncoding P.bitEncoding) := by
  let Word := listBitEncoding aEncoding
  let State := rawCompactAcceptedStateEncoding Word P.bitEncoding
  let Entry := rawCompactTranscriptEntryEncoding Word P.bitEncoding
  let Transcript := listBitEncoding Entry
  let Tail := prodBitEncoding State Transcript
  let Thread := rawCompactCandidateThreadStateEncoding
    aEncoding P.bitEncoding
  let Input := prodBitEncoding Thread Word
  let thread : Program _ _ Input Thread :=
    projectFirst Thread Word
  let word : Program _ _ Input Word :=
    projectSecond Thread Word
  let degree : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding Tail).comp thread
  let stateTranscript : Program _ _ Input Tail :=
    (projectSecond unaryNatBitEncoding Tail).comp thread
  let state : Program _ _ Input State :=
    (projectFirst State Transcript).comp stateTranscript
  let transcript : Program _ _ Input Transcript :=
    (projectSecond State Transcript).comp stateTranscript
  let inserted : Program _ _ Input
      (prodBitEncoding State Entry) :=
    (canonicalCompactGeneratedCandidateProgram P aEncoding
      generators boundConstant exponent).comp
        (degree.fanout (state.fanout word))
  let nextState : Program _ _ Input State :=
    (projectFirst State Entry).comp inserted
  let entry : Program _ _ Input Entry :=
    (projectSecond State Entry).comp inserted
  let nextTranscript : Program _ _ Input Transcript :=
    (appendSingletonFramedList Entry).comp
      (transcript.fanout entry)
  exact degree.fanout (nextState.fanout nextTranscript)

/-- The candidate thread program computes the canonical candidate thread. -/
@[simp] theorem canonicalCompactCandidateThreadProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ)
    (degree : ℕ)
    (state : RawCompactAcceptedState (List A) P.K)
    (transcript : List (RawCompactTranscriptEntry (List A) P.K))
    (word : List A) :
    (canonicalCompactCandidateThreadProgram P aEncoding
      generators boundConstant exponent).run
        ((degree, (state, transcript)), word) =
      let result :=
        (canonicalCompactGeneratedCandidateProgram P aEncoding
          generators boundConstant exponent).run
            (degree, (state, word))
      (degree, (result.1, transcript ++ [result.2])) := by
  rfl

end SymPlGH.Bridge
