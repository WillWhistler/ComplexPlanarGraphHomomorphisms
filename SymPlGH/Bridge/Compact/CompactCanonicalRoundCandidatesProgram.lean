module

public import SymPlGH.Bridge.Compact.CompactGeneratorWordCandidatesProgram
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Bridge.CanonicalPrintedBuilderPacket

/-!
# Costed adaptive candidate-list production for one compact round

The generator order is fixed by the finite palette. Accepted sample
words are read from the physical compact state, so the candidate list
depends on the preceding accepted insertions. Its order is exactly
the sample-major order of the algebraic compact round.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The program producing the candidate list of one compact round. -/
noncomputable def canonicalCompactRoundCandidatesProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A) :
    Program (RawCompactAcceptedState (List A) P.K)
      (List (List A))
      (rawCompactAcceptedStateEncoding
        (listBitEncoding aEncoding) P.bitEncoding)
      (listBitEncoding (listBitEncoding aEncoding)) := by
  let Word := listBitEncoding aEncoding
  let Samples := listBitEncoding Word
  let State := rawCompactAcceptedStateEncoding
    Word P.bitEncoding
  let Rest := prodBitEncoding
    (listBitEncoding
      (prodBitEncoding natBitEncoding
        (listBitEncoding P.bitEncoding)))
    (listBitEncoding
      (listBitEncoding
        (prodBitEncoding Word P.bitEncoding)))
  let samples : Program _ _ State Samples :=
    projectFirst Samples Rest
  let order : Program _ _ State Word :=
    constant State Word (canonicalGeneratorOrder (A := A))
  exact (compactGeneratorWordCandidatesProgram aEncoding).comp
    (order.fanout samples)

/-- The round candidates program lists the candidates of a round. -/
@[simp] theorem canonicalCompactRoundCandidatesProgram_run
    {d : ℕ} (P : Presentation d)
    {A : Type} [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (state : RawCompactAcceptedState (List A) P.K) :
    (canonicalCompactRoundCandidatesProgram P aEncoding).run
      state =
    generatorWordCandidates (canonicalGeneratorOrder (A := A))
      state.1 := by
  change (compactGeneratorWordCandidatesProgram aEncoding).run
    (canonicalGeneratorOrder (A := A), state.1) = _
  exact compactGeneratorWordCandidatesProgram_run aEncoding _ _

end SymPlGH.Bridge
