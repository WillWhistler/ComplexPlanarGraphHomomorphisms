module

public import SymPlGH.Problem.Black.BlackProjectedFaceSuccessor
public import SymPlGH.Problem.BlackBigon.BlackBigonMixedSuccessor
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedSelectedReplay

/-!
# Install the paid black-bigon groups at the selected host

The grouped word handles are grafted at the printed surviving
root sockets. The retired host is located in the resolved
projected roster and removed at the same position in both banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonProjectedSuccessor := natBitEncoding
abbrev Names_blackBigonProjectedSuccessor := listBitEncoding N_blackBigonProjectedSuccessor
abbrev BlackBigonProjectedSuccessor.Tags := listBitEncoding boolBitEncoding
open BlackBigonProjectedSuccessor
abbrev Pair_blackBigonProjectedSuccessor := prodBitEncoding N_blackBigonProjectedSuccessor N_blackBigonProjectedSuccessor
abbrev Group_blackBigonProjectedSuccessor := prodBitEncoding addressedWordBits Pair_blackBigonProjectedSuccessor
abbrev BlackBigonProjectedSuccessor.Step := fieldedCheckerboardStepBits
abbrev Roots_blackBigonProjectedSuccessor := rootRosterBits
abbrev State_blackBigonProjectedSuccessor := boundHostStateBits
abbrev BlackBigonProjectedSuccessor.Store := hostOccurrenceStorageBits
abbrev BlackBigonProjectedSuccessor.Hosts := boundHostRosterBits
abbrev BlackBigonProjectedSuccessor.Layouts := liveHostSlotDirectoryBits
abbrev BlackBigonProjectedSuccessor.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
abbrev Row_blackBigonProjectedSuccessor := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackBigonProjectedSuccessor := listBitEncoding Row_blackBigonProjectedSuccessor
abbrev BlackBigonProjectedSuccessor.Banks := prodBitEncoding Rows_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor
abbrev InputRoot := prodBitEncoding Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)
abbrev BlackBigonProjectedSuccessor.Frame := prodBitEncoding Layouts Paths
abbrev Context_blackBigonProjectedSuccessor := prodBitEncoding Banks Frame
abbrev Input_blackBigonProjectedSuccessor := prodBitEncoding Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot Context_blackBigonProjectedSuccessor)
abbrev BlackBigonProjectedSuccessor.Retired := prodBitEncoding N_blackBigonProjectedSuccessor (prodBitEncoding State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)
abbrev GraftInput := prodBitEncoding Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot (prodBitEncoding Retired Frame))
abbrev GraftOutput := prodBitEncoding blackBigonMixedSuccessorBits (prodBitEncoding N_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)

/-- The grouped packet and the numbered root and host state
at the same black-bigon clock. -/
abbrev BlackBigonProjectedSuccessorInput :=
  (AddressedWord × (ℕ × ℕ)) ×
    ((FieldedCheckerboardStep × (RootRoster × BoundHostState)) ×
      ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
        (LiveHostSlotDirectory × (DecoderStripPaths × DecoderStripPaths))))

/-- Install both groups at the printed sockets using the already
selected and erased physical and projected rows. -/
def blackBigonProjectedGraftProgram : Program _ _ GraftInput GraftOutput := by
  let group := projectFirst Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot (prodBitEncoding Retired Frame))
  let packet := projectSecond Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot (prodBitEncoding Retired Frame))
  let before := (projectFirst InputRoot (prodBitEncoding Retired Frame)).comp packet
  let context := (projectSecond InputRoot (prodBitEncoding Retired Frame)).comp packet
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp before
  let roots := (projectFirst Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp before)
  let state := (projectSecond Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp before)
  let kept := (projectFirst Retired Frame).comp context
  let oldStore := (projectFirst Store Hosts).comp state
  let oldFringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp oldStore
  let oldNames := (projectFirst Names_blackBigonProjectedSuccessor Tags).comp oldFringe
  let oldTags := (projectSecond Names_blackBigonProjectedSuccessor Tags).comp oldFringe
  let graft := blackBigonRootGraftProgram.comp
    ((step.fanout roots).fanout (((projectSecond addressedWordBits Pair_blackBigonProjectedSuccessor).comp group).fanout oldNames))
  let nextRoots := (projectFirst Roots_blackBigonProjectedSuccessor Names_blackBigonProjectedSuccessor).comp graft
  let nextNames := (projectSecond Roots_blackBigonProjectedSuccessor Names_blackBigonProjectedSuccessor).comp graft
  let nextTags := (appendFramedList boolBitEncoding).comp
    (oldTags.fanout (constant GraftInput Tags [false,true]))
  let directory := nextNames.fanout nextTags
  let nextStore := directory.fanout ((projectSecond rootFringeDirectoryBits
      (listBitEncoding hostPassageBindingBits)).comp oldStore)
  let remaining := (projectSecond Store Hosts).comp
    ((projectFirst State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor).comp ((projectSecond N_blackBigonProjectedSuccessor (prodBitEncoding State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)).comp kept))
  let next := nextStore.fanout remaining
  let frame := (projectSecond Retired Frame).comp context
  let layouts := (projectFirst Layouts Paths).comp frame
  let paths := (projectSecond Layouts Paths).comp frame
  let refresh := liveCornerLayoutRefreshProgram.comp
    (((nextRoots.fanout directory).fanout paths).fanout
        (((flattenFramedList boundHostSlotBits).comp remaining).fanout layouts))
  let history := ((projectFirst addressedWordBits Pair_blackBigonProjectedSuccessor).comp group).fanout (nextRoots.fanout next)
  let survivors := ((projectFirst N_blackBigonProjectedSuccessor (prodBitEncoding State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)).comp kept).fanout
    ((projectSecond State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor).comp ((projectSecond N_blackBigonProjectedSuccessor (prodBitEncoding State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)).comp kept))
  exact (history.fanout refresh).fanout survivors

/-- Locate the host and install two supplied grouped handles. -/
def blackBigonProjectedSuccessorProgram :
    Program BlackBigonProjectedSuccessorInput _ Input_blackBigonProjectedSuccessor GraftOutput := by
  let group := projectFirst Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot Context_blackBigonProjectedSuccessor)
  let packet := projectSecond Group_blackBigonProjectedSuccessor (prodBitEncoding InputRoot Context_blackBigonProjectedSuccessor)
  let before := (projectFirst InputRoot Context_blackBigonProjectedSuccessor).comp packet
  let context := (projectSecond InputRoot Context_blackBigonProjectedSuccessor).comp packet
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp before
  let state := (projectSecond Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp before)
  let banks := (projectFirst Banks Frame).comp context
  let kept := projectedLiveHostRetirementProgram.comp (step.fanout (state.fanout banks))
  let frame := (projectSecond Banks Frame).comp context
  exact blackBigonProjectedGraftProgram.comp (group.fanout (before.fanout (kept.fanout frame)))

attribute [local irreducible] projectedLiveHostRetirementProgram liveCornerLayoutRefreshProgram

abbrev BlackBigonProjectedSuccessor.Mounted := prodBitEncoding groupedWordStateBits Names_blackBigonProjectedSuccessor
abbrev ClockState := prodBitEncoding Mounted InputRoot
abbrev BlackBigonProjectedSuccessor.ClockInput := prodBitEncoding ClockState Context_blackBigonProjectedSuccessor
abbrev BlackBigonProjectedSuccessor.Visits := listBitEncoding archivedHostLeafPathBits
abbrev BlackBigonProjectedSuccessor.Emission := prodBitEncoding sortedFringeGroupedStateBits Visits
abbrev BlackBigonProjectedSuccessor.ClockOutput := prodBitEncoding GraftOutput (prodBitEncoding Names_blackBigonProjectedSuccessor Visits)

/-- The old words and strip handles at the printed clock, with
the physical state and the two projected banks. -/
abbrev BlackBigonProjectedClockInput :=
  ((GroupedWordState × List ℕ) × (FieldedCheckerboardStep × (RootRoster × BoundHostState))) ×
    ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
      (LiveHostSlotDirectory × (DecoderStripPaths × DecoderStripPaths)))

/-- The graft, selected index and surviving rows, together with
the transient replay handles and ordered sweep visits. -/
abbrev BlackBigonProjectedClockOutput :=
  (BlackBigonMixedSuccessor × (ℕ × List (List ProjectedHostLocalInstruction))) ×
    (List ℕ × List ArchivedHostLeafPath)

/-- The bit encoding of `BlackBigonProjectedClockInput`. -/
abbrev blackBigonProjectedClockInputBits : BitEncoding BlackBigonProjectedClockInput := ClockInput

/-- Replay the selected row before erasure and pass the resulting
handles to the graft at that same retirement index. The replay's
receipt follows the paid handles into the next clock. -/
def blackBigonProjectedClockWithReplayProgram {Receipt : Type} (receipt : BitEncoding Receipt) (missing : Receipt)
    (action : BlackHostReplayProgram (prodBitEncoding blackBigonProjectedReplayOutputBits receipt)) :
    Program BlackBigonProjectedClockInput (Option (BlackBigonProjectedClockOutput × Receipt))
      ClockInput (optionBitEncoding (prodBitEncoding ClockOutput receipt)) := by
  let before := projectFirst ClockState Context_blackBigonProjectedSuccessor
  let context := projectSecond ClockState Context_blackBigonProjectedSuccessor
  let mounted := (projectFirst Mounted InputRoot).comp before
  let old := (projectSecond Mounted InputRoot).comp before
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp old
  let state := (projectSecond Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonProjectedSuccessor State_blackBigonProjectedSuccessor)).comp old)
  let banks := (projectFirst Banks Frame).comp context
  let kept := projectedLiveHostRetirementProgram.comp (step.fanout (state.fanout banks))
  let index := (projectFirst N_blackBigonProjectedSuccessor (prodBitEncoding State_blackBigonProjectedSuccessor Rows_blackBigonProjectedSuccessor)).comp kept
  let store := (projectFirst Store Hosts).comp state
  let directory := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp store
  let names := (projectFirst Names_blackBigonProjectedSuccessor Tags).comp directory
  let words := ((projectFirst groupedWordStateBits Names_blackBigonProjectedSuccessor).comp mounted).fanout
    (names.fanout ((projectSecond groupedWordStateBits Names_blackBigonProjectedSuccessor).comp mounted))
  let entry := prodBitEncoding Emission receipt
  let replay := (selectedBlackHostReplayProgram entry action).comp ((words.fanout step).fanout (index.fanout banks))
  let value := (optionGetD entry (BlackBigonProjectedReplayOutput.empty,missing)).comp replay
  let payload := (projectFirst Emission receipt).comp value
  let grouped := (projectFirst sortedFringeGroupedStateBits Visits).comp payload
  let group := (projectFirst Group_blackBigonProjectedSuccessor Names_blackBigonProjectedSuccessor).comp grouped
  let graft := blackBigonProjectedGraftProgram.comp
    (group.fanout (old.fanout (kept.fanout ((projectSecond Banks Frame).comp context))))
  let sweep := ((projectSecond Group_blackBigonProjectedSuccessor Names_blackBigonProjectedSuccessor).comp grouped).fanout
    ((projectSecond sortedFringeGroupedStateBits Visits).comp payload)
  let answer := prodBitEncoding ClockOutput receipt
  let present := (optionSome answer).comp ((graft.fanout sweep).fanout ((projectSecond Emission receipt).comp value))
  let absent := constant ClockInput (optionBitEncoding answer) none
  exact (selectByBool (optionBitEncoding answer)).comp
    (((optionIsSome entry).comp replay).fanout (present.fanout absent))

attribute [local irreducible] blackBigonProjectedGraftProgram selectedBlackHostReplayProgram

attribute [local irreducible] blackBigonProjectedClockWithReplayProgram

end SymPlGH.Record
