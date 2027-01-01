module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOuterPaths

/-!
# Carry the outer paths through the same paid word fold

The complete output of one measured visit supplies both the next
word state and the new outer register rows. The next visit uses
that same state, in the original numbered order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_blackBigonStackFanOuterFold := natBitEncoding
abbrev BlackBigonStackFanOuterFold.Names := listBitEncoding N_blackBigonStackFanOuterFold
open BlackBigonStackFanOuterFold
abbrev BlackBigonStackFanOuterFold.Order := listBitEncoding boolBitEncoding
abbrev BlackBigonStackFanOuterFold.Visits := listBitEncoding (prodBitEncoding N_blackBigonStackFanOuterFold N_blackBigonStackFanOuterFold)
abbrev BlackBigonStackFanOuterFold.Clock := prodBitEncoding fieldedCheckerboardStepBits (prodBitEncoding rootRosterBits N_blackBigonStackFanOuterFold)
abbrev BlackBigonStackFanOuterFold.Word := prodBitEncoding addressedWordBits Names
abbrev Path_blackBigonStackFanOuterFold := decoderStripPathsBits
abbrev BlackBigonStackFanOuterFold.PathState := prodBitEncoding Path_blackBigonStackFanOuterFold Names
abbrev BlackBigonStackFanOuterFold.Maybe := optionBitEncoding blackBigonStackFanCarryBits
abbrev BlackBigonStackFanOuterFold.Fan := blackBigonSeamFanReplayOutputBits
abbrev BlackBigonStackFanOuterFold.Result := optionBitEncoding Fan
abbrev BlackBigonStackFanOuterFold.Thread := blackBigonStackFanThreadBits
abbrev BlackBigonStackFanOuterFold.Command := blackBigonStackFanCommandBits
abbrev MarkedVisit := prodBitEncoding liveHostProjectorMarkBits (prodBitEncoding N_blackBigonStackFanOuterFold N_blackBigonStackFanOuterFold)

/-- The outer state of the fan fold: the thread and the decoder paths. -/
abbrev BlackBigonStackFanOuterState := BlackBigonStackFanThread × DecoderStripPaths
/-- The bit encoding of `BlackBigonStackFanOuterState`, as pairs of `Thread` and `Path`. -/
abbrev blackBigonStackFanOuterStateBits : BitEncoding BlackBigonStackFanOuterState := prodBitEncoding Thread Path_blackBigonStackFanOuterFold

abbrev State_blackBigonStackFanOuterFold := blackBigonStackFanOuterStateBits
abbrev Input_blackBigonStackFanOuterFold := prodBitEncoding State_blackBigonStackFanOuterFold Command
abbrev BlackBigonStackFanOuterFold.Emission := prodBitEncoding Result Input_blackBigonStackFanOuterFold

def blackBigonStackFanWithOuterNext : Program (Option BlackBigonSeamFanReplayOutput ×
    (BlackBigonStackFanOuterState × BlackBigonStackFanCommand)) BlackBigonStackFanOuterState Emission State_blackBigonStackFanOuterFold := by
  let reply := projectFirst Result Input_blackBigonStackFanOuterFold
  let prior := projectSecond Result Input_blackBigonStackFanOuterFold
  let state := (projectFirst State_blackBigonStackFanOuterFold Command).comp prior
  let old := (projectFirst Thread Path_blackBigonStackFanOuterFold).comp state
  let oldOuter := (projectSecond Thread Path_blackBigonStackFanOuterFold).comp state
  let clock := (projectFirst Clock Maybe).comp old
  let order := (projectSecond MarkedVisit Order).comp ((projectSecond State_blackBigonStackFanOuterFold Command).comp prior)
  let output := (optionGetD Fan (([],[]),(([],[]),[]),[])).comp reply
  let nextWords := (projectFirst Word (prodBitEncoding PathState Visits)).comp output
  let changes := (projectSecond Word (prodBitEncoding PathState Visits)).comp output
  let nextPaths := (projectFirst PathState Visits).comp changes
  let mates := (projectSecond PathState Visits).comp changes
  let affected := (optionIsSome Fan).comp reply
  let data := (selectByBool Maybe).comp (affected.fanout
    (((optionSome blackBigonStackFanCarryBits).comp (nextWords.fanout nextPaths)).fanout
        (constant Emission Maybe none)))
  let written := blackBigonFanOuterPathsProgram.comp ((oldOuter.fanout order).fanout mates)
  let outer := (selectByBool Path_blackBigonStackFanOuterFold).comp (affected.fanout (written.fanout oldOuter))
  exact (clock.fanout data).fanout outer

/-- Retain the exact mate row from the already executed fan. -/
def copyFanOuterStepProgram (replay : CopyFanReplayProgram) :
    Program (BlackBigonStackFanOuterState × BlackBigonStackFanCommand)
    BlackBigonStackFanOuterState Input_blackBigonStackFanOuterFold State_blackBigonStackFanOuterFold :=
  blackBigonStackFanWithOuterNext.comp
    (((copyFanStepReadProgram replay).comp (((projectFirst Thread Path_blackBigonStackFanOuterFold).comp (projectFirst State_blackBigonStackFanOuterFold Command)).fanout
      (projectSecond State_blackBigonStackFanOuterFold Command))).fanout (Program.identity Input_blackBigonStackFanOuterFold))

attribute [local irreducible] copyFanStepReadProgram blackBigonFanOuterPathsProgram

/-- Apply the measured chronological black-bigon fan to all path banks. -/
def blackBigonStackFanOuterStepProgram := copyFanOuterStepProgram blackBigonSeamFanReplayProgram

/-- Replay all visits in order with an explicit bound on the encoded state. -/
def copyFanOuterFoldProgram (replay : CopyFanReplayProgram) :=
  cappedThreadFold State_blackBigonStackFanOuterFold Command (copyFanOuterStepProgram replay) ((default,none),([],[]))

/-- Include the new live paths in the same counted fan replay. -/
def blackBigonStackFanOuterFoldProgram := copyFanOuterFoldProgram blackBigonSeamFanReplayProgram

end SymPlGH.Record
