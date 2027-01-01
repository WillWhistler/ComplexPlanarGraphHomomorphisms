module

public import SymPlGH.Problem.BlackBigon.BlackBigonLiveHostReplay
public import SymPlGH.Problem.BoundHostArchiveCensus

/-!
# Retire the host read by the live black-bigon program

The grouped replay and the deletion use the same original
anchor. Every other host retains its ordered slots and its
existing owner addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.BoundHostSlot

abbrev N_blackBigonLiveHostRetirement := natBitEncoding
abbrev BlackBigonLiveHostRetirement.Step := fieldedCheckerboardStepBits
open BlackBigonLiveHostRetirement
abbrev BlackBigonLiveHostRetirement.Clock := prodBitEncoding Step N_blackBigonLiveHostRetirement
abbrev State_blackBigonLiveHostRetirement := boundHostStateBits
abbrev BlackBigonLiveHostRetirement.Slot := boundHostSlotBits
abbrev BlackBigonLiveHostRetirement.Word := boundHostWordBits
abbrev BlackBigonLiveHostRetirement.Hosts := boundHostRosterBits
abbrev BlackBigonLiveHostRetirement.Store := hostOccurrenceStorageBits
abbrev BlackBigonLiveHostRetirement.Move := prodBitEncoding Clock State_blackBigonLiveHostRetirement
abbrev Rows_blackBigonLiveHostRetirement := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev BlackBigonLiveHostRetirement.Readings := prodBitEncoding Rows_blackBigonLiveHostRetirement liveHostSlotDirectoryBits
abbrev BlackBigonLiveHostRetirement.WordState := prodBitEncoding groupedWordStateBits
  (prodBitEncoding (listBitEncoding N_blackBigonLiveHostRetirement) (listBitEncoding N_blackBigonLiveHostRetirement))
abbrev Input_blackBigonLiveHostRetirement := prodBitEncoding WordState (prodBitEncoding Readings Move)
abbrev Replay_blackBigonLiveHostRetirement := prodBitEncoding sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)

def blackBigonOriginalAnchorProgram : Program (FieldedCheckerboardStep × ℕ) BoundHostSlot Clock Slot := by
  let marks := blackBigonStepSlotsProgram.comp (projectFirst Step N_blackBigonLiveHostRetirement)
  let corners := (projectFirst (prodBitEncoding N_blackBigonLiveHostRetirement N_blackBigonLiveHostRetirement) (prodBitEncoding N_blackBigonLiveHostRetirement N_blackBigonLiveHostRetirement)).comp marks
  let first := (projectFirst N_blackBigonLiveHostRetirement N_blackBigonLiveHostRetirement).comp corners
  let anchor := checkerboardBlackSocketPairProgram.comp ((projectSecond Step N_blackBigonLiveHostRetirement).fanout first)
  exact (sumInl checkerboardSocketPairBits (sumBitEncoding N_blackBigonLiveHostRetirement N_blackBigonLiveHostRetirement)).comp anchor

/-- The program retiring the host read by the live black-bigon program. -/
def blackBigonRetiredBoundHostProgram : Program ((FieldedCheckerboardStep × ℕ) × BoundHostState) BoundHostState Move State_blackBigonLiveHostRetirement := by
  let host := projectSecond Clock State_blackBigonLiveHostRetirement
  let anchor := blackBigonOriginalAnchorProgram.comp (projectFirst Clock State_blackBigonLiveHostRetirement)
  let rows := (projectSecond Store Hosts).comp host
  let keep : Program (((FieldedCheckerboardStep × ℕ) × BoundHostState) × List BoundHostSlot) Bool
      (prodBitEncoding Move Word) boolBitEncoding := by
    let hit := (rootWordHasPortProgram Slot).comp
      ((anchor.comp (projectFirst Move Word)).fanout (projectSecond Move Word))
    exact (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp hit
  exact ((projectFirst Store Hosts).comp host).fanout (retainedFramedFilter Move Word rows keep)

/-- Compute the two groups from the same host occurrence that
is removed from the live roster. -/
def blackBigonLiveHostReplayRetireProgram :
    Program ((GroupedWordState × (List ℕ × List ℕ)) ×
      ((List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory) × ((FieldedCheckerboardStep × ℕ) × BoundHostState)))
      ((((AddressedWord × (ℕ × ℕ)) × List ℕ) × List ArchivedHostLeafPath) × BoundHostState)
      Input_blackBigonLiveHostRetirement (prodBitEncoding Replay_blackBigonLiveHostRetirement State_blackBigonLiveHostRetirement) := by
  let words := projectFirst WordState (prodBitEncoding Readings Move)
  let sources := projectSecond WordState (prodBitEncoding Readings Move)
  let data := (projectFirst Readings Move).comp sources
  let chosen := (projectSecond Readings Move).comp sources
  let clock := (projectFirst Clock State_blackBigonLiveHostRetirement).comp chosen
  let old := (projectSecond Clock State_blackBigonLiveHostRetirement).comp chosen
  let hosts := (projectSecond Store Hosts).comp old
  let replay := leftBasedBlackBigonLiveHostReplayProgram.comp
    (words.fanout (data.fanout (clock.fanout hosts)))
  exact replay.fanout (blackBigonRetiredBoundHostProgram.comp chosen)

end SymPlGH.Record
