module

public import SymPlGH.Bridge.Compact.CompactCanonicalCapSourcePacket
public import SymPlGH.Bridge.Compact.CompactCandidateSourceCapProgram
public import SymPlGH.Bridge.Compact.CompactCandidateWitnessPhysicalPrefix
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactSelectedPacketUnconditionalProgram

/-!
# Source-capped candidate step with a physically generated feature row

The complete canonical builder source, raw accepted state, and next
positive word are the input. A standard-TM2 positive-word program
prints the actual bounded-monomial feature row. The resulting row is
passed to the source-capped candidate machine. The source packet is
still an explicit input, while adaptive production of the sequence of
candidate words and raw states remains a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem

/-- A cap source together with an accepted state and a candidate. -/
abbrev CanonicalCompactFeatureCandidateInput (A K : Type) :=
  CanonicalCompactCapSource A K ×
    (RawCompactAcceptedState (List A) K × List A)

/-- The bit encoding of `CanonicalCompactFeatureCandidateInput A K`. -/
noncomputable def canonicalCompactFeatureCandidateInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (CanonicalCompactFeatureCandidateInput A K) :=
  prodBitEncoding
    (canonicalCompactCapSourceEncoding aEncoding fieldEncoding)
    (prodBitEncoding
      (rawCompactAcceptedStateEncoding
        (listBitEncoding aEncoding) fieldEncoding)
      (listBitEncoding aEncoding))

/-- A standard-TM2 program that prints the candidate's entire feature
row and performs the source-capped compact insertion. The degree is
read from the source; the generator palette is fixed in the program. -/
noncomputable def canonicalCompactFeatureCandidateProgram
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ) :
    Program (CanonicalCompactFeatureCandidateInput A P.K)
      (RawCompactAcceptedState (List A) P.K ×
        RawCompactTranscriptEntry (List A) P.K)
      (canonicalCompactFeatureCandidateInputEncoding
        aEncoding P.bitEncoding)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding
          (listBitEncoding aEncoding) P.bitEncoding)
        (rawCompactTranscriptEntryEncoding
          (listBitEncoding aEncoding) P.bitEncoding)) := by
  let Source := canonicalCompactCapSourceEncoding
    aEncoding P.bitEncoding
  let State := rawCompactAcceptedStateEncoding
    (listBitEncoding aEncoding) P.bitEncoding
  let Word := listBitEncoding aEncoding
  let Tail := prodBitEncoding State Word
  let Input := canonicalCompactFeatureCandidateInputEncoding
    aEncoding P.bitEncoding
  let source : Program _ _ Input Source :=
    projectFirst Source Tail
  let tail : Program _ _ Input Tail :=
    projectSecond Source Tail
  let state : Program _ _ Input State :=
    (projectFirst State Word).comp tail
  let word : Program _ _ Input Word :=
    (projectSecond State Word).comp tail
  let degree : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding
      (rawBuilderInputPacketEncoding aEncoding P.bitEncoding)).comp
      source
  let row : Program _ _ Input
      (listBitEncoding P.bitEncoding) :=
    (certifiedPhysicalPositiveWordFeatureRowProgram
      P aEncoding generators).comp (degree.fanout word)
  let candidateInput : Program _ _ Input
      (rawCompactCandidateFeatureInputEncoding
        (listBitEncoding aEncoding) P.bitEncoding) :=
    (associateRightProduct State Word
      (listBitEncoding P.bitEncoding)).comp
        ((state.fanout word).fanout row)
  exact (rawCompactCandidateWithSourceCapProgram P Source
    (listBitEncoding aEncoding) boundConstant exponent).comp
      (source.fanout candidateInput)

/-- The feature candidate program computes the canonical candidate. -/
@[simp] theorem canonicalCompactFeatureCandidateProgram_run
    {d : ℕ} (P : Presentation d)
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (boundConstant exponent : ℕ)
    (source : CanonicalCompactCapSource A P.K)
    (state : RawCompactAcceptedState (List A) P.K)
    (word : List A) :
    (canonicalCompactFeatureCandidateProgram P aEncoding
      generators boundConstant exponent).run
        (source, (state, word)) =
      (rawCompactCandidateWithSourceCapProgram P
        (canonicalCompactCapSourceEncoding aEncoding
          P.bitEncoding)
        (listBitEncoding aEncoding)
        boundConstant exponent).run
          (source,
           (state,
            (word,
             (certifiedPhysicalPositiveWordFeatureRowProgram
               P aEncoding generators).run (source.1, word)))) := by
  rfl

end SymPlGH.Bridge
