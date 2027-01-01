module

public import SymPlGH.Bridge.Compact.CompactCanonicalCappedRoundProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalRoundThreadPolynomial
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# A costed adaptive compact round from degree and prior raw state

The complete source word is unary degree paired with the current raw
accepted state. A standard-TM2 monomial-budget printer measures that
word and prints a unary thread cap. The candidate-thread transcript
starts empty, then the unconditional capped round machine runs.
Fixed candidate and round cap constants are parameters here; their
source-paid choices and exactness on supplied tables are proved in a
separate theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program performing one compact round from the degree and the prior state. -/
noncomputable def canonicalCompactRoundFromSourceProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent : ℕ) :
    Program (ℕ × RawCompactAcceptedState (List A) P.K)
      (ℕ × RawCompactCandidateThreadState A P.K)
      (canonicalCompactRoundSourceEncoding P aEncoding)
      (cappedThreadStateEncoding
        (rawCompactCandidateThreadStateEncoding
          aEncoding P.bitEncoding)) := by
  let State := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Transcript := listBitEncoding
    (rawCompactTranscriptEntryEncoding
      (listBitEncoding aEncoding) P.bitEncoding)
  let Input := canonicalCompactRoundSourceEncoding P aEncoding
  let degree : Program _ _ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding State
  let raw : Program _ _ Input State :=
    projectSecond unaryNatBitEncoding State
  let emptyTranscript : Program _ _ Input Transcript :=
    constant Input Transcript []
  let thread : Program _ _ Input
      (rawCompactCandidateThreadStateEncoding
        aEncoding P.bitEncoding) :=
    degree.fanout (raw.fanout emptyTranscript)
  let cap : Program _ _ Input unaryNatBitEncoding :=
    physicalMonomialBudget Input roundConstant roundExponent
  exact (canonicalCompactCappedRoundProgram P aEncoding
    generators candidateConstant candidateExponent).comp
      (cap.fanout thread)

/-- The round-from-source program computes one round. -/
@[simp] theorem canonicalCompactRoundFromSourceProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent degree : ℕ)
    (raw : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactRoundFromSourceProgram P aEncoding
      generators candidateConstant candidateExponent
      roundConstant roundExponent).run (degree, raw) =
      (canonicalCompactCappedRoundProgram P aEncoding
        generators candidateConstant candidateExponent).run
          (roundConstant *
            ((canonicalCompactRoundSourceEncoding P aEncoding).size
              (degree, raw) + 1) ^ roundExponent,
           (degree, (raw, []))) := by
  change
    (canonicalCompactCappedRoundProgram P aEncoding
      generators candidateConstant candidateExponent).run
        ((physicalMonomialBudget
          (canonicalCompactRoundSourceEncoding P aEncoding)
          roundConstant roundExponent).run (degree, raw),
         (degree, (raw, []))) = _
  rw [physicalMonomialBudget_run]

end SymPlGH.Bridge
