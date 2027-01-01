module

public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical accepted-row append for the compact builder

An accepted compact sample appends three aligned fields: the genuine
sample label, the numeric pivot and remainder row, and its normalized
coefficient row. This file builds one standard polynomial-time TM2
program for that append on explicit framed data. Its input is the
already produced accepted packet; the feature-row, pivot-search, and
witness-coefficient producers are separate kernels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Labels, numeric pivot/remainder rows, and normalized witness
coefficient rows. The corresponding three lists are aligned by the
outer compact-state invariant. -/
abbrev RawCompactAcceptedState (A K : Type) :=
  List A × (List (ℕ × List K) × List (List (A × K)))

/-- One accepted sample's literal append payload. -/
abbrev RawCompactAcceptedPacket (A K : Type) :=
  A × ((ℕ × List K) × List (A × K))

/-- The bit encoding of `RawCompactAcceptedState A K`. -/
def rawCompactAcceptedStateEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactAcceptedState A K) :=
  let row := listBitEncoding fieldEncoding
  let pivotRow := prodBitEncoding natBitEncoding row
  let coefficientRow :=
    listBitEncoding (prodBitEncoding aEncoding fieldEncoding)
  prodBitEncoding (listBitEncoding aEncoding)
    (prodBitEncoding
      (listBitEncoding pivotRow)
      (listBitEncoding coefficientRow))

/-- The bit encoding of `RawCompactAcceptedPacket A K`. -/
def rawCompactAcceptedPacketEncoding
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    BitEncoding (RawCompactAcceptedPacket A K) :=
  let row := listBitEncoding fieldEncoding
  let coefficientRow :=
    listBitEncoding (prodBitEncoding aEncoding fieldEncoding)
  prodBitEncoding aEncoding
    (prodBitEncoding
      (prodBitEncoding natBitEncoding row) coefficientRow)

/-- Three framed-list appends, assembled from standard structured
TM2 kernels and product projections. -/
noncomputable def rawCompactAcceptedAppendProgram
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K) :
    Program
      (RawCompactAcceptedState A K ×
        RawCompactAcceptedPacket A K)
      (RawCompactAcceptedState A K)
      (prodBitEncoding
        (rawCompactAcceptedStateEncoding aEncoding fieldEncoding)
        (rawCompactAcceptedPacketEncoding aEncoding fieldEncoding))
      (rawCompactAcceptedStateEncoding aEncoding fieldEncoding) := by
  let row := listBitEncoding fieldEncoding
  let pivotRow := prodBitEncoding natBitEncoding row
  let coefficientRow :=
    listBitEncoding (prodBitEncoding aEncoding fieldEncoding)
  let labels := listBitEncoding aEncoding
  let rows := listBitEncoding pivotRow
  let weights := listBitEncoding coefficientRow
  let stateTail := prodBitEncoding rows weights
  let stateEncoding := rawCompactAcceptedStateEncoding
    aEncoding fieldEncoding
  let packetTail := prodBitEncoding pivotRow coefficientRow
  let packetEncoding := rawCompactAcceptedPacketEncoding
    aEncoding fieldEncoding
  let inputEncoding := prodBitEncoding stateEncoding packetEncoding
  let old : Program _ _ inputEncoding stateEncoding :=
    projectFirst stateEncoding packetEncoding
  let packet : Program _ _ inputEncoding packetEncoding :=
    projectSecond stateEncoding packetEncoding
  let oldLabels : Program _ _ inputEncoding labels :=
    (projectFirst labels stateTail).comp old
  let oldTail : Program _ _ inputEncoding stateTail :=
    (projectSecond labels stateTail).comp old
  let oldRows : Program _ _ inputEncoding rows :=
    (projectFirst rows weights).comp oldTail
  let oldWeights : Program _ _ inputEncoding weights :=
    (projectSecond rows weights).comp oldTail
  let newLabel : Program _ _ inputEncoding aEncoding :=
    (projectFirst aEncoding packetTail).comp packet
  let newTail : Program _ _ inputEncoding packetTail :=
    (projectSecond aEncoding packetTail).comp packet
  let newRow : Program _ _ inputEncoding pivotRow :=
    (projectFirst pivotRow coefficientRow).comp newTail
  let newWeights : Program _ _ inputEncoding coefficientRow :=
    (projectSecond pivotRow coefficientRow).comp newTail
  let appendLabels : Program _ _ inputEncoding labels :=
    (appendFramedList aEncoding).comp
      (oldLabels.fanout
        ((singletonFramedList aEncoding).comp newLabel))
  let appendRows : Program _ _ inputEncoding rows :=
    (appendFramedList pivotRow).comp
      (oldRows.fanout
        ((singletonFramedList pivotRow).comp newRow))
  let appendWeights : Program _ _ inputEncoding weights :=
    (appendFramedList coefficientRow).comp
      (oldWeights.fanout
        ((singletonFramedList coefficientRow).comp newWeights))
  exact appendLabels.fanout
    (appendRows.fanout appendWeights)

/-- The append program adds an accepted packet to the raw compact state. -/
@[simp] theorem rawCompactAcceptedAppendProgram_run
    {A K : Type} (aEncoding : BitEncoding A)
    (fieldEncoding : BitEncoding K)
    (state : RawCompactAcceptedState A K)
    (packet : RawCompactAcceptedPacket A K) :
    (rawCompactAcceptedAppendProgram aEncoding
      fieldEncoding).run (state, packet) =
      (state.1 ++ [packet.1],
        (state.2.1 ++ [packet.2.1],
          state.2.2 ++ [packet.2.2])) := by
  simp [rawCompactAcceptedAppendProgram,
    rawCompactAcceptedStateEncoding,
    rawCompactAcceptedPacketEncoding]

end SymPlGH.Bridge
