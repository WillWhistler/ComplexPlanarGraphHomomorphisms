module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBoundArchive
public import SymPlGH.Problem.Projected.ProjectedLiveHostRetirement
public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedSelectedReplay
public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedTipPacket
public import SymPlGH.Problem.White.WhiteBigonProjectedArchiveAppend

/-!
# Freeze both reads of the detached black-leaf host

Both banks use the index of the original flag in the resolved
live roster. The saved rows keep their stored reference order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.Record.SavedHostTree
open SymPlGH.NativeOwner SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafProjectedFreeze := natBitEncoding
abbrev Row_blackLeafProjectedFreeze := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_blackLeafProjectedFreeze := listBitEncoding Row_blackLeafProjectedFreeze
abbrev BlackLeafProjectedFreeze.Banks := prodBitEncoding Rows_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze
open BlackLeafProjectedFreeze
abbrev BlackLeafProjectedFreeze.Raw := listBitEncoding archivedHostLocalInstructionBits
abbrev BlackLeafProjectedFreeze.Archive := listBitEncoding Raw
abbrev State_blackLeafProjectedFreeze := boundHostStateBits
abbrev BlackLeafProjectedFreeze.Slots := boundHostWordBits
abbrev BlackLeafProjectedFreeze.Store := hostOccurrenceStorageBits
abbrev BlackLeafProjectedFreeze.Physical := boundHostRosterBits
abbrev BlackLeafProjectedFreeze.Step := fieldedCheckerboardStepBits
abbrev BlackLeafProjectedFreeze.Clock := prodBitEncoding Step (prodBitEncoding State_blackLeafProjectedFreeze Banks)
abbrev BlackLeafProjectedFreeze.Read := prodBitEncoding Archive liveHostSlotDirectoryBits
abbrev Input_blackLeafProjectedFreeze := prodBitEncoding Clock Read
abbrev BlackLeafProjectedFreeze.Retired := prodBitEncoding N_blackLeafProjectedFreeze (prodBitEncoding State_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze)
abbrev Output_blackLeafProjectedFreeze := prodBitEncoding Retired (prodBitEncoding Slots (prodBitEncoding Archive Rows_blackLeafProjectedFreeze))

/-- The input of the projected freeze. -/
abbrev BlackLeafProjectedFreezeInput :=
  (FieldedCheckerboardStep × (BoundHostState ×
    (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))) ×
    (List (List ArchivedHostLocalInstruction) × LiveHostSlotDirectory)

/-- The output of the projected freeze. -/
abbrev BlackLeafProjectedFreezeOutput :=
  (ℕ × (BoundHostState × List (List ProjectedHostLocalInstruction))) ×
    (List BoundHostSlot × (List (List ArchivedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))

/-- Save the raw slot instructions and the compressed projected
row from the same pre-erasure index. -/
def blackLeafProjectedFreezeProgram :
    Program BlackLeafProjectedFreezeInput BlackLeafProjectedFreezeOutput Input_blackLeafProjectedFreeze Output_blackLeafProjectedFreeze := by
  let clock := projectFirst Clock Read
  let archive := projectSecond Clock Read
  let kept := projectedLiveHostRetirementProgram.comp clock
  let index := (projectFirst N_blackLeafProjectedFreeze (prodBitEncoding State_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze)).comp kept
  let before := (projectSecond Step (prodBitEncoding State_blackLeafProjectedFreeze Banks)).comp clock
  let state := (projectFirst State_blackLeafProjectedFreeze Banks).comp before
  let banks := (projectSecond State_blackLeafProjectedFreeze Banks).comp before
  let saved := (projectFirst Rows_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze).comp banks
  let current := (projectSecond Rows_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze).comp banks
  let slots := (selectFramedListGetD Slots []).comp (index.fanout ((projectSecond Store Physical).comp state))
  let projected := (selectFramedListGetD Row_blackLeafProjectedFreeze []).comp (index.fanout current)
  let layouts := (projectSecond Archive liveHostSlotDirectoryBits).comp archive
  let raw := liveHostArcInstructionsProgram.comp (layouts.fanout slots)
  let old := (projectFirst Archive liveHostSlotDirectoryBits).comp archive
  let appendRaw := (appendFramedList Raw).comp (old.fanout ((singletonFramedList Raw).comp raw))
  let appendProjected := (appendFramedList Row_blackLeafProjectedFreeze).comp (saved.fanout ((singletonFramedList Row_blackLeafProjectedFreeze).comp projected))
  exact kept.fanout (slots.fanout (appendRaw.fanout appendProjected))

attribute [local irreducible] projectedLiveHostRetirementProgram liveHostArcInstructionsProgram

attribute [local irreducible] blackLeafProjectedFreezeProgram

abbrev Names_blackLeafProjectedFreeze := listBitEncoding N_blackLeafProjectedFreeze
abbrev Roots_blackLeafProjectedFreeze := rootRosterBits
abbrev Pair_blackLeafProjectedFreeze := prodBitEncoding N_blackLeafProjectedFreeze N_blackLeafProjectedFreeze
abbrev Group_blackLeafProjectedFreeze := prodBitEncoding addressedWordBits Pair_blackLeafProjectedFreeze
abbrev BlackLeafProjectedFreeze.Visits := listBitEncoding archivedHostLeafPathBits
abbrev BlackLeafProjectedFreeze.Mounted := prodBitEncoding (prodBitEncoding groupedWordStateBits Names_blackLeafProjectedFreeze) Roots_blackLeafProjectedFreeze
abbrev BlackLeafProjectedFreeze.ClockInput := prodBitEncoding Mounted Input_blackLeafProjectedFreeze
abbrev BlackLeafProjectedFreeze.Emission := prodBitEncoding sortedFringeGroupedStateBits Visits
abbrev BlackLeafProjectedFreeze.ClockOutput := prodBitEncoding Output_blackLeafProjectedFreeze
  (prodBitEncoding (prodBitEncoding Names_blackLeafProjectedFreeze Roots_blackLeafProjectedFreeze) (prodBitEncoding blackLeafNumberedTipInputBits Visits))

/-- The input of the projected clock. -/
abbrev BlackLeafProjectedClockInput :=
  ((GroupedWordState × List ℕ) × RootRoster) × BlackLeafProjectedFreezeInput

/-- The output of the projected clock. -/
abbrev BlackLeafProjectedClockOutput :=
  BlackLeafProjectedFreezeOutput × ((List ℕ × RootRoster) ×
    (BlackLeafNumberedTipInput × List ArchivedHostLeafPath))

/-- The selected old host supplies both saved tapes and the paid
replay used by the base graft and the numbered detached tip. -/
def blackLeafProjectedClockWithReplayProgram {Receipt : Type} (receipt : BitEncoding Receipt) (missing : Receipt)
    (action : BlackHostReplayProgram (prodBitEncoding blackBigonProjectedReplayOutputBits receipt)) :
    Program BlackLeafProjectedClockInput (Option (BlackLeafProjectedClockOutput × Receipt))
      ClockInput (optionBitEncoding (prodBitEncoding ClockOutput receipt)) := by
  let mounted := projectFirst Mounted Input_blackLeafProjectedFreeze
  let archive := projectSecond Mounted Input_blackLeafProjectedFreeze
  let oldWords := (projectFirst (prodBitEncoding groupedWordStateBits Names_blackLeafProjectedFreeze) Roots_blackLeafProjectedFreeze).comp mounted
  let roots := (projectSecond (prodBitEncoding groupedWordStateBits Names_blackLeafProjectedFreeze) Roots_blackLeafProjectedFreeze).comp mounted
  let clock := (projectFirst Clock Read).comp archive
  let step := (projectFirst Step (prodBitEncoding State_blackLeafProjectedFreeze Banks)).comp clock
  let old := (projectSecond Step (prodBitEncoding State_blackLeafProjectedFreeze Banks)).comp clock
  let banks := (projectSecond State_blackLeafProjectedFreeze Banks).comp old
  let state := (projectFirst State_blackLeafProjectedFreeze Banks).comp old
  let freeze := blackLeafProjectedFreezeProgram.comp archive
  let index := (projectFirst N_blackLeafProjectedFreeze (prodBitEncoding State_blackLeafProjectedFreeze Rows_blackLeafProjectedFreeze)).comp
    ((projectFirst Retired (prodBitEncoding Slots (prodBitEncoding Archive Rows_blackLeafProjectedFreeze))).comp freeze)
  let store := (projectFirst Store Physical).comp state
  let fringe := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp store
  let names := (projectFirst Names_blackLeafProjectedFreeze (listBitEncoding boolBitEncoding)).comp fringe
  let word := (projectFirst groupedWordStateBits Names_blackLeafProjectedFreeze).comp oldWords
  let strips := (projectSecond groupedWordStateBits Names_blackLeafProjectedFreeze).comp oldWords
  let entry := prodBitEncoding Emission receipt
  let replay := (selectedBlackHostReplayProgram entry action).comp
    (((word.fanout (names.fanout strips)).fanout step).fanout (index.fanout banks))
  let value := (optionGetD entry (BlackBigonProjectedReplayOutput.empty,missing)).comp replay
  let payload := (projectFirst Emission receipt).comp value
  let paid := (projectFirst sortedFringeGroupedStateBits Visits).comp payload
  let group := (projectFirst Group_blackLeafProjectedFreeze Names_blackLeafProjectedFreeze).comp paid
  let handles := (projectSecond addressedWordBits Pair_blackLeafProjectedFreeze).comp group
  let base := blackLeafBaseGroupProgram.comp ((step.fanout handles).fanout (names.fanout roots))
  let freshWords := (projectFirst addressedWordBits Pair_blackLeafProjectedFreeze).comp group
  let originalEmpty := (projectSecond addressedWordBits N_blackLeafProjectedFreeze).comp word
  let tip := (((freshWords.fanout originalEmpty).fanout ((projectSecond Group_blackLeafProjectedFreeze Names_blackLeafProjectedFreeze).comp paid)).fanout handles).fanout
    (step.fanout roots)
  let complete := freeze.fanout (base.fanout (tip.fanout
      ((projectSecond sortedFringeGroupedStateBits Visits).comp payload)))
  let answer := prodBitEncoding ClockOutput receipt
  let present := (optionSome answer).comp (complete.fanout ((projectSecond Emission receipt).comp value))
  let absent := constant ClockInput (optionBitEncoding answer) none
  exact (selectByBool (optionBitEncoding answer)).comp
    (((optionIsSome entry).comp replay).fanout (present.fanout absent))

attribute [local irreducible] selectedBlackHostReplayProgram blackLeafBaseGroupProgram

attribute [local irreducible] blackLeafProjectedClockWithReplayProgram

end SymPlGH.Record
