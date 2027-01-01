module

public import SymPlGH.Problem.BlackBigon.BlackBigonMeasuredFanRoot

/-!
# Run the measured tag-one fan from the chronological host banks

The projected retirement selects the same pre-erasure host used by
both grouped handles. Its two-stack receipt enters the measured
fan before the grouped handles are installed on the next row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonMeasuredClock := natBitEncoding
abbrev Names_blackBigonMeasuredClock := listBitEncoding N_blackBigonMeasuredClock
abbrev BlackBigonMeasuredClock.Step := fieldedCheckerboardStepBits
open BlackBigonMeasuredClock
abbrev Roots_blackBigonMeasuredClock := rootRosterBits
abbrev State_blackBigonMeasuredClock := boundHostStateBits
abbrev BlackBigonMeasuredClock.Layout := liveHostSlotDirectoryBits
abbrev BlackBigonMeasuredClock.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
abbrev Rows_blackBigonMeasuredClock := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev BlackBigonMeasuredClock.Banks := prodBitEncoding Rows_blackBigonMeasuredClock Rows_blackBigonMeasuredClock
abbrev BlackBigonMeasuredClock.Frame := prodBitEncoding Layout Paths
abbrev Context_blackBigonMeasuredClock := prodBitEncoding Banks Frame
abbrev BlackBigonMeasuredClock.Mounted := prodBitEncoding groupedWordStateBits Names_blackBigonMeasuredClock
abbrev BlackBigonMeasuredClock.Before := prodBitEncoding Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)
abbrev BlackBigonMeasuredClock.Enter := prodBitEncoding Mounted Before
abbrev BlackBigonMeasuredClock.Clock := blackBigonProjectedClockInputBits
abbrev BlackBigonMeasuredClock.Receipt := blackBigonStackReplayOutputBits
abbrev BlackBigonMeasuredClock.Answer := optionBitEncoding blackBigonStackFanRootOutputBits
abbrev Input_blackBigonMeasuredClock := prodBitEncoding Clock Names_blackBigonMeasuredClock
abbrev BlackBigonMeasuredClock.Mount := prodBitEncoding Receipt Input_blackBigonMeasuredClock
abbrev Output_blackBigonMeasuredClock := optionBitEncoding (prodBitEncoding Receipt Answer)

/-- The input of the measured clock. -/
abbrev BlackBigonMeasuredClockInput := BlackBigonProjectedClockInput × List ℕ
/-- The output of the measured clock. -/
abbrev BlackBigonMeasuredClockOutput := BlackBigonStackReplayOutput × Option BlackBigonStackFanRootOutput
/-- The bit encoding of `BlackBigonMeasuredClockInput`. -/
abbrev blackBigonMeasuredClockInputBits : BitEncoding BlackBigonMeasuredClockInput := Input_blackBigonMeasuredClock

/-- Read the stack from the selected live resolved host before
changing either of its chronological banks. -/
def blackBigonMeasuredClockStackProgram : Program BlackBigonProjectedClockInput (Option BlackBigonStackReplayOutput)
    Clock (optionBitEncoding Receipt) := by
  let enter := projectFirst Enter Context_blackBigonMeasuredClock
  let mounted := (projectFirst Mounted Before).comp enter
  let before := (projectSecond Mounted Before).comp enter
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)).comp before
  let state := (projectSecond Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)).comp before)
  let banks := (projectFirst Banks Frame).comp (projectSecond Enter Context_blackBigonMeasuredClock)
  let retired := projectedLiveHostRetirementProgram.comp (step.fanout (state.fanout banks))
  let index := (projectFirst N_blackBigonMeasuredClock (prodBitEncoding State_blackBigonMeasuredClock Rows_blackBigonMeasuredClock)).comp retired
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let directory := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let old := (projectFirst Names_blackBigonMeasuredClock (listBitEncoding boolBitEncoding)).comp directory
  let words := ((projectFirst groupedWordStateBits Names_blackBigonMeasuredClock).comp mounted).fanout
    (old.fanout ((projectSecond groupedWordStateBits Names_blackBigonMeasuredClock).comp mounted))
  exact (selectedBlackHostReplayProgram Receipt blackBigonStackReplayProgram).comp
    ((words.fanout step).fanout (index.fanout banks))

attribute [local irreducible] projectedLiveHostRetirementProgram selectedBlackHostReplayProgram
  blackBigonStackReplayProgram blackBigonMeasuredStackFanRootProgram

def mountMeasuredFan : Program (BlackBigonStackReplayOutput × BlackBigonMeasuredClockInput)
    (Option BlackBigonStackFanRootOutput) Mount Answer := by
  let receipt := projectFirst Receipt Input_blackBigonMeasuredClock
  let params := projectSecond Receipt Input_blackBigonMeasuredClock
  let body := (projectFirst Clock Names_blackBigonMeasuredClock).comp params
  let old := (projectFirst Enter Context_blackBigonMeasuredClock).comp body
  let before := (projectSecond Mounted Before).comp old
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)).comp before
  let roots := (projectFirst Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)).comp before)
  let state := (projectSecond Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock).comp ((projectSecond Step (prodBitEncoding Roots_blackBigonMeasuredClock State_blackBigonMeasuredClock)).comp before)
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let directory := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let fresh := (lengthFramedList N_blackBigonMeasuredClock).comp ((projectFirst Names_blackBigonMeasuredClock (listBitEncoding boolBitEncoding)).comp directory)
  let clock := step.fanout (roots.fanout fresh)
  let ctx := (projectSecond Enter Context_blackBigonMeasuredClock).comp body
  let layouts := (projectSecond Banks Frame).comp ctx
  let paths := (projectSecond Layout Paths).comp layouts
  let corners := (projectSecond Clock Names_blackBigonMeasuredClock).comp params
  let prepared := clock.fanout (receipt.fanout (corners.fanout paths))
  let retained := state.fanout (((projectFirst Banks Frame).comp ctx).fanout ((projectFirst Layout Paths).comp layouts))
  exact blackBigonMeasuredStackFanRootProgram.comp (prepared.fanout retained)

/-- Retain the paid stack alongside the result of the measured
fan and the numbered successor of the same old host. -/
def blackBigonMeasuredClockProgram : Program BlackBigonMeasuredClockInput (Option BlackBigonMeasuredClockOutput)
    Input_blackBigonMeasuredClock Output_blackBigonMeasuredClock :=
  (mapOptionWithRetained mountMeasuredFan default).comp
    ((blackBigonMeasuredClockStackProgram.comp (projectFirst Clock Names_blackBigonMeasuredClock)).fanout (Program.identity Input_blackBigonMeasuredClock))

attribute [local irreducible] blackBigonMeasuredClockStackProgram

end SymPlGH.Record
