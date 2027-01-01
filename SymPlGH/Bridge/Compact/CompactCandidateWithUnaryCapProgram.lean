module

public import SymPlGH.Bridge.FieldCappedWitnessPivotFold
public import SymPlGH.Bridge.Compact.CompactCandidateWitnessPhysicalPrefix
public import SymPlGH.Bridge.Compact.CompactAcceptedStatePhysicalSemantics
public import SymPlGH.Core.ExactPivotCompactInsert
public import SymPlGH.Core.Finite.FiniteGeneratorFeatureRound
public import SymPlGH.Core.BoundedMonomialMatrixAction
public import SymPlGH.Core.ExactPivotSearch
public import SymPlGH.Bridge.Compact.CompactCandidateWithSuppliedFeatureProgram
public import SymPlGH.Bridge.Compact.CompactReducedCandidateStepRun
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Bridge.Compact.CompactCanonicalTranscriptFunction
public import SymPlGH.Bridge.FieldNormalizedRemainderWitnessProgram
public import SymPlGH.Bridge.Compact.CompactRawWitnessRowsProgram

/-!
# Total costed one-candidate machine with an explicit unary cap

The caller supplies a unary bound on every actual witnessed-reduction
prefix. The machine reconstructs stored witnessed rows from the raw
accepted state, runs the capped physical fold, and prints the next
raw state with its canonical transcript entry. The cap is a visible
input resource, and the exactness theorem retains its prefix premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

/-- A unary cap together with an accepted state, a candidate and its feature row. -/
abbrev RawCompactCappedCandidateInput (A K : Type) :=
  ℕ × (RawCompactAcceptedState A K × (A × List K))

/-- The bit encoding of `RawCompactCappedCandidateInput A K`. -/
noncomputable def rawCompactCappedCandidateInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactCappedCandidateInput A K) :=
  prodBitEncoding unaryNatBitEncoding
    (rawCompactCandidateFeatureInputEncoding aEncoding
      fieldEncoding)

/-- Standard-TM2 one-candidate connector from unary cap, raw
accepted state, candidate label, and its literal feature row. -/
noncomputable def rawCompactCandidateWithUnaryCapProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (aEncoding : BitEncoding A) :
    Program (RawCompactCappedCandidateInput A P.K)
      (RawCompactAcceptedState A P.K ×
        RawCompactTranscriptEntry A P.K)
      (rawCompactCappedCandidateInputEncoding aEncoding
        P.bitEncoding)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding aEncoding P.bitEncoding)
        (rawCompactTranscriptEntryEncoding aEncoding
          P.bitEncoding)) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let W := listBitEncoding (prodBitEncoding aEncoding E)
  let FoldState := prodBitEncoding L W
  let CappedState := cappedWitnessStateEncoding P aEncoding
  let State := rawCompactAcceptedStateEncoding aEncoding E
  let Candidate := rawCompactCandidateFeatureInputEncoding
    aEncoding E
  let Tail := prodBitEncoding aEncoding L
  let Input := rawCompactCappedCandidateInputEncoding aEncoding E
  let cap : Program _ _ Input unaryNatBitEncoding :=
    projectFirst unaryNatBitEncoding Candidate
  let rest : Program _ _ Input Candidate :=
    projectSecond unaryNatBitEncoding Candidate
  let old : Program _ _ Input State :=
    (projectFirst State Tail).comp rest
  let candidateTail : Program _ _ Input Tail :=
    (projectSecond State Tail).comp rest
  let candidate : Program _ _ Input aEncoding :=
    (projectFirst aEncoding L).comp candidateTail
  let row : Program _ _ Input L :=
    (projectSecond aEncoding L).comp candidateTail
  let initial : Program _ _ Input CappedState :=
    cap.fanout (row.fanout (constant Input W []))
  let stored : Program _ _ Input
      (listBitEncoding (cappedWitnessEntryEncoding P aEncoding)) :=
    (rawCompactWitnessRowsProgram P aEncoding).comp old
  let folded : Program _ _ Input CappedState :=
    (cappedWitnessPivotFoldProgram P aEncoding).comp
      (initial.fanout stored)
  let reduced : Program _ _ Input FoldState :=
    (projectSecond unaryNatBitEncoding FoldState).comp folded
  let postInput : Program _ _ Input
      (rawCompactReducedCandidateInputEncoding aEncoding E) :=
    old.fanout (candidate.fanout reduced)
  exact (rawCompactReducedCandidateStepProgram P aEncoding).comp
    postInput

end SymPlGH.Bridge
