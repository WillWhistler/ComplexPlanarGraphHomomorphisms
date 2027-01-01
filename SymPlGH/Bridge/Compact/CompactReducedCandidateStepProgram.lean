module

public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Bridge.Compact.CompactTranscriptReplayProgram
public import SymPlGH.Bridge.FieldNormalizedRemainderWitnessProgram
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Standard TM2 branch and packet from one reduced candidate

Input contains the current raw compact state, a candidate label,
and the exact output of its witnessed pivot fold: numeric remainder
and repeated raw weighted labels. The program scans the remainder,
normalizes its accepted-row witness, appends an accepted packet, and
emits the canonical true or false transcript entry. A false entry
contains the fixed empty dummy packet.

This is a complete standard polynomial-time TM2 for the *post-fold*
connector. Its caller must produce the exact witnessed-fold output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Semantic input to one post-fold compact candidate connector. -/
abbrev RawCompactReducedCandidateInput (A K : Type) :=
  RawCompactAcceptedState A K ×
    (A × (List K × List (A × K)))

/-- The bit encoding of `RawCompactReducedCandidateInput A K`. -/
def rawCompactReducedCandidateInputEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactReducedCandidateInput A K) :=
  prodBitEncoding
    (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
    (prodBitEncoding aEncoding
      (prodBitEncoding (listBitEncoding fieldEncoding)
        (listBitEncoding
          (prodBitEncoding aEncoding fieldEncoding))))

/-- Standard-machine post-fold branch, accepted-state update, and
canonical transcript entry. The witness-normalization machine runs
on all inputs, including rejected ones; the false branch discards it. -/
noncomputable def rawCompactReducedCandidateStepProgram
    {d : ℕ} (P : Presentation d)
    {A : Type} [DecidableEq A] [BEq A] [LawfulBEq A]
    [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]
    (aEncoding : BitEncoding A) :
    Program
      (RawCompactReducedCandidateInput A P.K)
      (RawCompactAcceptedState A P.K ×
        RawCompactTranscriptEntry A P.K)
      (rawCompactReducedCandidateInputEncoding
        aEncoding P.bitEncoding)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding
          aEncoding P.bitEncoding)
        (rawCompactTranscriptEntryEncoding
          aEncoding P.bitEncoding)) := by
  let E := P.bitEncoding
  let L := listBitEncoding E
  let W := listBitEncoding (prodBitEncoding aEncoding E)
  let Reduced := prodBitEncoding L W
  let Candidate := prodBitEncoding aEncoding Reduced
  let State := rawCompactAcceptedStateEncoding aEncoding E
  let Input := rawCompactReducedCandidateInputEncoding aEncoding E
  let PivotRow := prodBitEncoding natBitEncoding L
  let PacketTail := prodBitEncoding PivotRow W
  let Packet := rawCompactAcceptedPacketEncoding aEncoding E
  let Entry := rawCompactTranscriptEntryEncoding aEncoding E
  let LabelList := listBitEncoding aEncoding
  let PivotRows := listBitEncoding PivotRow
  let WeightRows := listBitEncoding W
  let StateTail := prodBitEncoding PivotRows WeightRows
  let old : Program _ _ Input State := projectFirst State Candidate
  let tail : Program _ _ Input Candidate := projectSecond State Candidate
  let sample : Program _ _ Input aEncoding :=
    (projectFirst aEncoding Reduced).comp tail
  let reduced : Program _ _ Input Reduced :=
    (projectSecond aEncoding Reduced).comp tail
  let remainder : Program _ _ Input L :=
    (projectFirst L W).comp reduced
  let weights : Program _ _ Input W :=
    (projectSecond L W).comp reduced
  let oldSamples : Program _ _ Input LabelList :=
    (projectFirst LabelList StateTail).comp old
  let pivot : Program _ _ Input natBitEncoding :=
    P.fieldFirstNonzeroIndexProgram.comp remainder
  let width : Program _ _ Input natBitEncoding :=
    (lengthFramedList E).comp remainder
  let accepted : Program _ _ Input boolBitEncoding :=
    lessThan.comp (pivot.fanout width)
  let normalized : Program _ _ Input W :=
    (fieldNormalizedRemainderWitnessProgram P aEncoding).comp
      (oldSamples.fanout (sample.fanout weights))
  let packet : Program _ _ Input Packet :=
    sample.fanout ((pivot.fanout remainder).fanout normalized)
  let zero : Program _ _ Input natBitEncoding :=
    constant Input natBitEncoding 0
  let emptyRow : Program _ _ Input L := constant Input L []
  let emptyWeights : Program _ _ Input W := constant Input W []
  let dummy : Program _ _ Input Packet :=
    sample.fanout ((zero.fanout emptyRow).fanout emptyWeights)
  let selectedPacket : Program _ _ Input Packet :=
    (selectByBool Packet).comp
      (accepted.fanout (packet.fanout dummy))
  let entry : Program _ _ Input Entry :=
    accepted.fanout selectedPacket
  let appended : Program _ _ Input State :=
    (rawCompactAcceptedAppendProgram aEncoding E).comp
      (old.fanout packet)
  let nextState : Program _ _ Input State :=
    (selectByBool State).comp
      (accepted.fanout (appended.fanout old))
  exact nextState.fanout entry

end SymPlGH.Bridge
