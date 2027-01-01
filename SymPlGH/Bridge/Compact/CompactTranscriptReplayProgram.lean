module

public import SymPlGH.Bridge.Compact.CompactAcceptedStateAppendProgram
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Standard TM2 replay of a supplied compact insertion transcript

Each transcript entry carries a Boolean acceptance flag and a full
accepted-row packet. A false entry's packet is ignored. The program
filters accepted entries, projects the three packet fields, and
appends their framed lists to a supplied raw compact state. It is a
complete standard polynomial-time TM2 by composition of
structured programs, with no global intermediate-fold hypothesis.

This replays a supplied transcript; producing and authenticating its
flags and packets is a separate obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- A transcript entry: an acceptance flag and a packet. -/
abbrev RawCompactTranscriptEntry (A K : Type) :=
  Bool × RawCompactAcceptedPacket A K

/-- The bit encoding of `RawCompactTranscriptEntry A K`. -/
def rawCompactTranscriptEntryEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactTranscriptEntry A K) :=
  prodBitEncoding boolBitEncoding
    (rawCompactAcceptedPacketEncoding aEncoding fieldEncoding)

/-- The exact functional transcript specification. -/
def rawCompactTranscriptReplay
    {A K : Type}
    (state : RawCompactAcceptedState A K)
    (entries : List (RawCompactTranscriptEntry A K)) :
    RawCompactAcceptedState A K :=
  let accepted := (entries.filter fun entry => entry.1).map Prod.snd
  (state.1 ++ accepted.map Prod.fst,
    (state.2.1 ++ accepted.map (fun packet => packet.2.1),
      state.2.2 ++ accepted.map (fun packet => packet.2.2)))

/-- Source-paid replay from the complete physical transcript. -/
noncomputable def rawCompactTranscriptReplayProgram
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    Program
      (RawCompactAcceptedState A K ×
        List (RawCompactTranscriptEntry A K))
      (RawCompactAcceptedState A K)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
        (listBitEncoding
          (rawCompactTranscriptEntryEncoding
            aEncoding fieldEncoding)))
      (rawCompactAcceptedStateEncoding aEncoding fieldEncoding) := by
  let row := listBitEncoding fieldEncoding
  let pivotRow := prodBitEncoding natBitEncoding row
  let coefficientRow :=
    listBitEncoding (prodBitEncoding aEncoding fieldEncoding)
  let labelList := listBitEncoding aEncoding
  let pivotRowList := listBitEncoding pivotRow
  let coefficientRowList := listBitEncoding coefficientRow
  let stateTail := prodBitEncoding pivotRowList coefficientRowList
  let stateEncoding := rawCompactAcceptedStateEncoding
    aEncoding fieldEncoding
  let packetTail := prodBitEncoding pivotRow coefficientRow
  let packetEncoding := rawCompactAcceptedPacketEncoding
    aEncoding fieldEncoding
  let entryEncoding := rawCompactTranscriptEntryEncoding
    aEncoding fieldEncoding
  let transcriptEncoding := listBitEncoding entryEncoding
  let inputEncoding := prodBitEncoding stateEncoding transcriptEncoding
  let old : Program _ _ inputEncoding stateEncoding :=
    projectFirst stateEncoding transcriptEncoding
  let transcript : Program _ _ inputEncoding transcriptEncoding :=
    projectSecond stateEncoding transcriptEncoding
  let accepted : Program _ _ inputEncoding
      (listBitEncoding packetEncoding) :=
    (mapFramedList
      (projectSecond boolBitEncoding packetEncoding)).comp
      ((filterFramedList
        (projectFirst boolBitEncoding packetEncoding)).comp
          transcript)
  let oldLabels : Program _ _ inputEncoding labelList :=
    (projectFirst labelList stateTail).comp old
  let oldTail : Program _ _ inputEncoding stateTail :=
    (projectSecond labelList stateTail).comp old
  let oldPivotRows : Program _ _ inputEncoding pivotRowList :=
    (projectFirst pivotRowList coefficientRowList).comp oldTail
  let oldCoefficientRows : Program _ _ inputEncoding
      coefficientRowList :=
    (projectSecond pivotRowList coefficientRowList).comp oldTail
  let packetLabels : Program _ _ inputEncoding labelList :=
    (mapFramedList (projectFirst aEncoding packetTail)).comp accepted
  let packetTails : Program _ _ inputEncoding
      (listBitEncoding packetTail) :=
    (mapFramedList (projectSecond aEncoding packetTail)).comp accepted
  let packetPivotRows : Program _ _ inputEncoding pivotRowList :=
    (mapFramedList (projectFirst pivotRow coefficientRow)).comp
      packetTails
  let packetCoefficientRows : Program _ _ inputEncoding
      coefficientRowList :=
    (mapFramedList (projectSecond pivotRow coefficientRow)).comp
      packetTails
  let labels : Program _ _ inputEncoding labelList :=
    (appendFramedList aEncoding).comp
      (oldLabels.fanout packetLabels)
  let pivotRows : Program _ _ inputEncoding pivotRowList :=
    (appendFramedList pivotRow).comp
      (oldPivotRows.fanout packetPivotRows)
  let coefficientRows : Program _ _ inputEncoding
      coefficientRowList :=
    (appendFramedList coefficientRow).comp
      (oldCoefficientRows.fanout packetCoefficientRows)
  exact labels.fanout
    (pivotRows.fanout coefficientRows)

/-- The transcript replay program computes the replay of the entries from the accepted state. -/
@[simp] theorem rawCompactTranscriptReplayProgram_run
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K)
    (state : RawCompactAcceptedState A K)
    (entries : List (RawCompactTranscriptEntry A K)) :
    (rawCompactTranscriptReplayProgram aEncoding
      fieldEncoding).run (state, entries) =
      rawCompactTranscriptReplay state entries := by
  simp [rawCompactTranscriptReplayProgram,
    rawCompactTranscriptReplay,
    rawCompactAcceptedStateEncoding,
    rawCompactAcceptedPacketEncoding,
    rawCompactTranscriptEntryEncoding,
    projectFirst, List.map_map, Function.comp_def]

end SymPlGH.Bridge
