module

public import SymPlGH.Bridge.Compact.CompactCanonicalRoundFromSourceProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalCandidateThreadFoldSemantics
public import SymPlGH.Bridge.Compact.CompactSuppliedRoundRawPrefixSize
/-!
# Costed raw-state update for one adaptive compact round

The physically generated source cap and candidate transcript are
internal to the round machine. Its public output retains only unary
degree and the updated raw accepted state, which is the state needed
by the next adaptive round. Every field is produced by a standard-
TM2 program; no recognition of valid raw states is claimed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The polynomial-time program sending `(degree, raw)` to the second and third components
    `(result.2.1, result.2.2.1)` of the round run from the source `(degree, raw)`. -/
noncomputable def canonicalCompactRoundUpdateProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent : ℕ) :
    Program (ℕ × RawCompactAcceptedState (List A) P.K)
      (ℕ × RawCompactAcceptedState (List A) P.K)
      (canonicalCompactRoundSourceEncoding P aEncoding)
      (canonicalCompactRoundSourceEncoding P aEncoding) := by
  let Raw := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Entry := rawCompactTranscriptEntryEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Transcript := listBitEncoding Entry
  let Thread := rawCompactCandidateThreadStateEncoding
    aEncoding P.bitEncoding
  let Capped := cappedThreadStateEncoding Thread
  let inner := canonicalCompactRoundFromSourceProgram
    P aEncoding generators candidateConstant candidateExponent
      roundConstant roundExponent
  let thread : Program _ _ Capped Thread :=
    projectSecond unaryNatBitEncoding Thread
  let degree : Program _ _ Thread unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding
      (prodBitEncoding Raw Transcript)
  let tail : Program _ _ Thread
      (prodBitEncoding Raw Transcript) :=
    projectSecond unaryNatBitEncoding
      (prodBitEncoding Raw Transcript)
  let raw : Program _ _ Thread Raw :=
    (projectFirst Raw Transcript).comp tail
  exact (degree.fanout raw).comp (thread.comp inner)

/-- The round update program computes one round update. -/
@[simp] theorem canonicalCompactRoundUpdateProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (candidateConstant candidateExponent
      roundConstant roundExponent degree : ℕ)
    (raw : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactRoundUpdateProgram P aEncoding generators
      candidateConstant candidateExponent roundConstant
      roundExponent).run (degree, raw) =
      let result := (canonicalCompactRoundFromSourceProgram
        P aEncoding generators candidateConstant candidateExponent
        roundConstant roundExponent).run (degree, raw)
      (result.2.1, result.2.2.1) := by
  rfl

end SymPlGH.Bridge
