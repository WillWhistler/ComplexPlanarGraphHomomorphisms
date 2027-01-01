module

public import SymPlGH.Bridge.Compact.CompactCanonicalFeatureCandidateProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalSourceProgram

/-!
# Canonical one-candidate program from unary degree and compact state

The source packet and candidate feature row are both printed inside
this standard-TM2 program. The remaining public input is the unary
degree, current raw accepted state, and next positive word. This
module is one candidate step; it does not iterate a data-dependent
candidate list or claim a costed complete basis builder.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem

/-- A unary degree together with an accepted state and a candidate. -/
abbrev CanonicalCompactGeneratedCandidateInput (A K : Type) :=
  ℕ × (RawCompactAcceptedState (List A) K × List A)

/-- The bit encoding of `CanonicalCompactGeneratedCandidateInput A K`. -/
noncomputable def canonicalCompactGeneratedCandidateInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (CanonicalCompactGeneratedCandidateInput A K) :=
  prodBitEncoding unaryNatBitEncoding
    (prodBitEncoding
      (rawCompactAcceptedStateEncoding
        (listBitEncoding aEncoding) fieldEncoding)
      (listBitEncoding aEncoding))

/-- Standard-TM2 candidate step that physically constructs both
the complete source packet and its exact positive-word feature row. -/
noncomputable def canonicalCompactGeneratedCandidateProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (CanonicalCompactGeneratedCandidateInput A P.K)
      (RawCompactAcceptedState (List A) P.K ×
        RawCompactTranscriptEntry (List A) P.K)
      (canonicalCompactGeneratedCandidateInputEncoding
        aEncoding P.bitEncoding)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding
          (listBitEncoding aEncoding) P.bitEncoding)
        (rawCompactTranscriptEntryEncoding
          (listBitEncoding aEncoding) P.bitEncoding)) := by
  let State := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Word := listBitEncoding aEncoding
  let Tail := prodBitEncoding State Word
  let Input := canonicalCompactGeneratedCandidateInputEncoding
    aEncoding P.bitEncoding
  let degree : Program _ _ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Tail
  let tail : Program _ _ Input Tail :=
    projectSecond unaryNatBitEncoding Tail
  let source : Program _ _ Input
      (canonicalCompactCapSourceEncoding
        aEncoding P.bitEncoding) :=
    (canonicalCompactCapSourceProgram P aEncoding generators).comp
      degree
  exact (canonicalCompactFeatureCandidateProgram P aEncoding
    generators boundConstant exponent).comp
      (source.fanout tail)

/-- The generated candidate program computes the canonical generated candidate. -/
@[simp] theorem canonicalCompactGeneratedCandidateProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ)
    (degree : ℕ)
    (state : RawCompactAcceptedState (List A) P.K)
    (word : List A) :
    (canonicalCompactGeneratedCandidateProgram P aEncoding
      generators boundConstant exponent).run
        (degree, (state, word)) =
      (canonicalCompactFeatureCandidateProgram P aEncoding
        generators boundConstant exponent).run
          (canonicalCompactCapSource P aEncoding generators
            degree, (state, word)) := by
  rfl

end SymPlGH.Bridge
