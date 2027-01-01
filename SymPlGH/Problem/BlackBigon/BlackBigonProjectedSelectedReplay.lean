module

public import SymPlGH.Problem.BlackBigon.BlackBigonProjectedReplay
public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect

/-!
# Group the resolved black-bigon row at the selected index

The grouping takes the same index as the paired host retirement.
It reads the corresponding old row before either bank is erased.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonProjectedSelectedReplay := natBitEncoding
abbrev BlackBigonProjectedSelectedReplay.Step := fieldedCheckerboardStepBits
open BlackBigonProjectedSelectedReplay
abbrev BlackBigonProjectedSelectedReplay.Words := prodBitEncoding groupedWordStateBits
  (prodBitEncoding (listBitEncoding N_blackBigonProjectedSelectedReplay) (listBitEncoding N_blackBigonProjectedSelectedReplay))
abbrev BlackBigonProjectedSelectedReplay.Tape := listBitEncoding projectedHostTokenBits
abbrev BlackBigonProjectedSelectedReplay.Tapes := listBitEncoding Tape
abbrev Rows_blackBigonProjectedSelectedReplay := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev BlackBigonProjectedSelectedReplay.Banks := prodBitEncoding Rows_blackBigonProjectedSelectedReplay Rows_blackBigonProjectedSelectedReplay
abbrev BlackBigonProjectedSelectedReplay.Request := prodBitEncoding Words Step
abbrev TableInput := prodBitEncoding Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Tapes)
private abbrev Output := optionBitEncoding blackBigonProjectedReplayOutputBits

/-- The input of the selected replay. -/
abbrev SelectedBlackHostReplayInput :=
  ((GroupedWordState × (List ℕ × List ℕ)) × FieldedCheckerboardStep) ×
    (ℕ × (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))

/-- The bit encoding of `SelectedBlackHostReplayInput`. -/
abbrev selectedBlackHostReplayInputBits : BitEncoding SelectedBlackHostReplayInput :=
  prodBitEncoding Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Banks)

/-- Replay programs with optional output. -/
abbrev BlackHostReplayProgram {A : Type} (output : BitEncoding A) :=
  Program BlackBigonProjectedReplayInput (Option A) blackBigonProjectedReplayInputBits (optionBitEncoding output)

/-- Read the given row of a resolved projected table. A missing
row yields no grouped replay. -/
def blackHostTapeReplayProgram {A : Type} (output : BitEncoding A) (action : BlackHostReplayProgram output) :
    Program (((GroupedWordState × (List ℕ × List ℕ)) × FieldedCheckerboardStep) × (ℕ × List (List ProjectedHostToken)))
      (Option A) TableInput (optionBitEncoding output) := by
  let request := projectFirst Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Tapes)
  let table := projectSecond Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Tapes)
  let index := (projectFirst N_blackBigonProjectedSelectedReplay Tapes).comp table
  let tapes := (projectSecond N_blackBigonProjectedSelectedReplay Tapes).comp table
  let fits := lessThan.comp (index.fanout ((lengthFramedList Tape).comp tapes))
  let chosen := (selectFramedListGetD Tape []).comp (index.fanout tapes)
  let words := (projectFirst Words Step).comp request
  let step := (projectSecond Words Step).comp request
  let replay := action.comp (words.fanout (step.fanout chosen))
  let result := optionBitEncoding output
  exact (selectByBool result).comp (fits.fanout (replay.fanout (constant TableInput result none)))

attribute [local irreducible] projectedLiveHostTapesProgram

/-- Resolve the shared archive and run the supplied replay on the
selected pre-erasure row. -/
def selectedBlackHostReplayProgram {A : Type} (output : BitEncoding A) (action : BlackHostReplayProgram output) :
    Program SelectedBlackHostReplayInput (Option A) selectedBlackHostReplayInputBits (optionBitEncoding output) :=
  let request := projectFirst Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Banks)
  let archive := projectSecond Request (prodBitEncoding N_blackBigonProjectedSelectedReplay Banks)
  let index := (projectFirst N_blackBigonProjectedSelectedReplay Banks).comp archive
  let tapes := projectedLiveHostTapesProgram.comp ((projectSecond N_blackBigonProjectedSelectedReplay Banks).comp archive)
  (blackHostTapeReplayProgram output action).comp (request.fanout (index.fanout tapes))

attribute [local irreducible] blackHostTapeReplayProgram

end SymPlGH.Record
