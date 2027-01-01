module

public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFoldRead
public import SymPlGH.Problem.OpenFoldedRootSplice

/-!
# Thread both stem replays on a folded hub

The entry stack visits the entering hub. The exit stack visits
that hub after moving the inward fringe occurrences into the
saved interval. Both stages share the growing word and path banks.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_openFoldedFanReplay := natBitEncoding
abbrev B_openFoldedFanReplay := boolBitEncoding
abbrev OpenFoldedFanReplay.Names := listBitEncoding N_openFoldedFanReplay
open OpenFoldedFanReplay
abbrev OpenFoldedFanReplay.Mark := liveHostProjectorMarkBits
abbrev OpenFoldedFanReplay.Visit := prodBitEncoding N_openFoldedFanReplay N_openFoldedFanReplay
abbrev OpenFoldedFanReplay.Visits := listBitEncoding Visit
abbrev OpenFoldedFanReplay.Command := blackBigonStackFanCommandBits
abbrev OpenFoldedFanReplay.Commands := listBitEncoding Command
private abbrev Fan := listBitEncoding physicalRootPortBits
abbrev OpenFoldedFanReplay.Clock := copyFanClockBits
abbrev OpenFoldedFanReplay.Step := fieldedCheckerboardStepBits
abbrev Roots_openFoldedFanReplay := rootRosterBits
abbrev Path_openFoldedFanReplay := decoderStripPathsBits
abbrev OpenFoldedFanReplay.Paths := prodBitEncoding Path_openFoldedFanReplay Path_openFoldedFanReplay
abbrev OpenFoldedFanReplay.Word := prodBitEncoding addressedWordBits Names
abbrev OpenFoldedFanReplay.Carry := blackBigonStackFanCarryBits
abbrev OpenFoldedFanReplay.Reply := optionBitEncoding Carry
abbrev OpenFoldedFanReplay.Thread := blackBigonStackFanThreadBits
abbrev State_openFoldedFanReplay := blackBigonStackFanOuterStateBits
abbrev OpenFoldedFanReplay.Opened := projectedCornerPairOpenOutputBits
abbrev OpenFoldedFanReplay.Origin := prodBitEncoding Clock Opened
abbrev Input_openFoldedFanReplay := degreeTwoOpenedFanFoldInputBits

abbrev OpenFoldedFanReplay.Batch := prodBitEncoding State_openFoldedFanReplay (prodBitEncoding Mark Visits)
abbrev OpenFoldedFanReplay.Replay := physicalCopyFanClockReplayProgram degreeTwoCopyFanSelector

def foldedFanCommandsProgram : Program (LiveHostProjectorMark × List (ℕ × ℕ))
    (List BlackBigonStackFanCommand) (prodBitEncoding Mark Visits) Commands :=
  retainedWordRow ((Program.identity (prodBitEncoding Mark Visit)).fanout
    (constant (prodBitEncoding Mark Visit) (listBitEncoding B_openFoldedFanReplay) []))

def foldedFanBatchProgram : Program
    (BlackBigonStackFanOuterState × (LiveHostProjectorMark × List (ℕ × ℕ))) BlackBigonStackFanOuterState Batch
        State_openFoldedFanReplay := by
  let state := projectFirst State_openFoldedFanReplay (prodBitEncoding Mark Visits)
  let request := projectSecond State_openFoldedFanReplay (prodBitEncoding Mark Visits)
  let mark := (projectFirst Mark Visits).comp request
  let thread := (projectFirst Thread Path_openFoldedFanReplay).comp state
  let clock := (projectFirst Clock Reply).comp thread
  let arms := degreeTwoCopyFanSelector.comp (clock.fanout mark)
  let commands := foldedFanCommandsProgram.comp request
  let cap := blackBigonFanBudgetProgram.comp (state.fanout (commands.fanout arms))
  exact (projectSecond unaryNatBitEncoding State_openFoldedFanReplay).comp
    ((copyFanOuterFoldProgram Replay).comp ((cap.fanout state).fanout commands))

attribute [local irreducible] copyFanOuterFoldProgram degreeTwoCopyFanSelector blackBigonFanBudgetProgram

abbrev OpenFoldedFanReplay.SlotRest := prodBitEncoding N_openFoldedFanReplay (prodBitEncoding N_openFoldedFanReplay B_openFoldedFanReplay)
abbrev D_openFoldedFanReplay := prodBitEncoding Word Paths
abbrev OrderedStates := prodBitEncoding State_openFoldedFanReplay State_openFoldedFanReplay

set_option maxRecDepth 2300 in
/-- Replay the entry list before the inward transfer and the
exit list after it. The second phase starts with the exact paid
word and path banks returned by the first. -/
def foldedWhiteOpenFanReplayProgram : Program DegreeTwoOpenedFanFoldInput
    (BlackBigonStackFanOuterState × BlackBigonStackFanOuterState) Input_openFoldedFanReplay OrderedStates := by
  let orig := projectFirst Origin D_openFoldedFanReplay
  let clock := (projectFirst Clock Opened).comp orig
  let opened := (projectSecond Clock Opened).comp orig
  let step := (projectFirst Step (prodBitEncoding Roots_openFoldedFanReplay N_openFoldedFanReplay)).comp clock
  let roots := (projectFirst Roots_openFoldedFanReplay N_openFoldedFanReplay).comp ((projectSecond Step (prodBitEncoding Roots_openFoldedFanReplay N_openFoldedFanReplay)).comp clock)
  let negative := (projectSecond Roots_openFoldedFanReplay N_openFoldedFanReplay).comp ((projectSecond Step (prodBitEncoding Roots_openFoldedFanReplay N_openFoldedFanReplay)).comp clock)
  let cropped := foldedWhiteCroppedRootRosterProgram.comp (step.fanout roots)
  let nextClock := step.fanout (cropped.fanout negative)
  let slots := foldedWhiteStepSlotsProgram.comp step
  let start := originalProjectedHostMarkProgram.comp ((projectFirst N_openFoldedFanReplay SlotRest).comp slots)
  let finish := originalProjectedHostMarkProgram.comp ((projectFirst N_openFoldedFanReplay B_openFoldedFanReplay).comp
    ((projectSecond N_openFoldedFanReplay (prodBitEncoding N_openFoldedFanReplay B_openFoldedFanReplay)).comp ((projectSecond N_openFoldedFanReplay SlotRest).comp slots)))
  let openedBody := prodBitEncoding (listBitEncoding projectedHostTokenBits) (prodBitEncoding Visits Visits)
  let registry := (projectFirst Names openedBody).comp opened
  let visits := (projectSecond (listBitEncoding projectedHostTokenBits) (prodBitEncoding Visits Visits)).comp
    ((projectSecond Names openedBody).comp opened)
  let words := (projectFirst Word Paths).comp (projectSecond Origin D_openFoldedFanReplay)
  let paths := (projectSecond Word Paths).comp (projectSecond Origin D_openFoldedFanReplay)
  let carry := words.fanout (((projectFirst Path_openFoldedFanReplay Path_openFoldedFanReplay).comp paths).fanout registry)
  let initial := (clock.fanout ((optionSome Carry).comp carry)).fanout ((projectSecond Path_openFoldedFanReplay Path_openFoldedFanReplay).comp paths)
  let entry := foldedFanBatchProgram.comp (initial.fanout (start.fanout ((projectFirst Visits Visits).comp visits)))
  let beforeExit := (nextClock.fanout ((projectSecond Clock Reply).comp ((projectFirst Thread Path_openFoldedFanReplay).comp entry))).fanout
    ((projectSecond Thread Path_openFoldedFanReplay).comp entry)
  let exit := foldedFanBatchProgram.comp (beforeExit.fanout (finish.fanout ((projectSecond Visits Visits).comp visits)))
  exact entry.fanout exit

attribute [local irreducible] foldedFanBatchProgram foldedWhiteStepSlotsProgram foldedWhiteCroppedRootRosterProgram

end SymPlGH.Record
