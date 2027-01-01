module

public import SymPlGH.Bridge.Compact.CompactCanonicalRoundCandidatesProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalCandidateThreadProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# Total capped adaptive compact round

The raw state determines the finite candidate list, and a unary cap
travels through its physical candidate-thread fold. Every arbitrary
input has a polynomially bounded prefix state because oversize
threads are reset. Exactness on a genuine round is conditional only
on a proved cap for its actual ordinary thread prefixes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A fixed reset value for malformed oversized outer-thread states. -/
def emptyRawCompactCandidateThreadState
    {A K : Type} : RawCompactCandidateThreadState A K :=
  (0, (([], ([], [])), []))

/-- Unconditional standard-TM2 round program with a visible unary
thread-size cap. It adaptively prints candidates from raw samples. -/
noncomputable def canonicalCompactCappedRoundProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (ℕ × RawCompactCandidateThreadState A P.K)
      (ℕ × RawCompactCandidateThreadState A P.K)
      (cappedThreadStateEncoding
        (rawCompactCandidateThreadStateEncoding
          aEncoding P.bitEncoding))
      (cappedThreadStateEncoding
        (rawCompactCandidateThreadStateEncoding
          aEncoding P.bitEncoding)) := by
  let Word := listBitEncoding aEncoding
  let State := rawCompactAcceptedStateEncoding Word P.bitEncoding
  let Transcript := listBitEncoding
    (rawCompactTranscriptEntryEncoding Word P.bitEncoding)
  let Thread := rawCompactCandidateThreadStateEncoding
    aEncoding P.bitEncoding
  let Capped := cappedThreadStateEncoding Thread
  let thread : Program _ _ Capped Thread :=
    projectSecond unaryNatBitEncoding Thread
  let tail : Program _ _ Capped
      (prodBitEncoding State Transcript) :=
    (projectSecond unaryNatBitEncoding
      (prodBitEncoding State Transcript)).comp thread
  let raw : Program _ _ Capped State :=
    (projectFirst State Transcript).comp tail
  let candidates : Program _ _ Capped
      (listBitEncoding Word) :=
    (canonicalCompactRoundCandidatesProgram P aEncoding).comp raw
  let client := canonicalCompactCandidateThreadProgram
    P aEncoding generators boundConstant exponent
  exact (cappedThreadFold Thread Word client
    emptyRawCompactCandidateThreadState).comp
      ((Program.identity Capped).fanout candidates)

/-- The capped round program computes one capped round. -/
@[simp] theorem canonicalCompactCappedRoundProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent cap : ℕ)
    (thread : RawCompactCandidateThreadState A P.K) :
    (canonicalCompactCappedRoundProgram P aEncoding
      generators boundConstant exponent).run (cap, thread) =
      (cappedThreadFold
        (rawCompactCandidateThreadStateEncoding
          aEncoding P.bitEncoding)
        (listBitEncoding aEncoding)
        (canonicalCompactCandidateThreadProgram P aEncoding
          generators boundConstant exponent)
        emptyRawCompactCandidateThreadState).run
          ((cap, thread),
           generatorWordCandidates (canonicalGeneratorOrder (A := A))
             thread.2.1.1) := by
  change (cappedThreadFold _ _ _ _).run
    ((cap, thread),
      (canonicalCompactRoundCandidatesProgram P aEncoding).run
        thread.2.1) = _
  rw [canonicalCompactRoundCandidatesProgram_run]

end SymPlGH.Bridge
