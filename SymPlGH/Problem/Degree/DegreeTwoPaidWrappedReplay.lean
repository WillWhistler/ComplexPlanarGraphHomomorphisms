module

public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFoldRead
public import SymPlGH.Problem.Degree.DegreeTwoWrappedReplay

/-!
# Replay both opened endpoint stacks before the saved middle

The arc reader runs on the entering archive and registry. The word
writer binds those arcs after the two endpoint fans have updated
both path banks and the word table. The original root roster still
selects the incoming fan for the saved middle.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted

abbrev N_degreeTwoPaidWrappedReplay := natBitEncoding
abbrev DegreeTwoPaidWrappedReplay.Names := listBitEncoding N_degreeTwoPaidWrappedReplay
open DegreeTwoPaidWrappedReplay
abbrev DegreeTwoPaidWrappedReplay.Hints := listBitEncoding unitBitEncoding
abbrev Path_degreeTwoPaidWrappedReplay := decoderStripPathsBits
abbrev DegreeTwoPaidWrappedReplay.Corners := prodBitEncoding Names Path_degreeTwoPaidWrappedReplay
abbrev DegreeTwoPaidWrappedReplay.Tape := listBitEncoding projectedHostTokenBits
abbrev Row_degreeTwoPaidWrappedReplay := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoPaidWrappedReplay := listBitEncoding Row_degreeTwoPaidWrappedReplay
abbrev Raw_degreeTwoPaidWrappedReplay := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoPaidWrappedReplay.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoPaidWrappedReplay.Bases := prodBitEncoding Rows_degreeTwoPaidWrappedReplay Rows_degreeTwoPaidWrappedReplay
abbrev DegreeTwoPaidWrappedReplay.Save := prodBitEncoding (prodBitEncoding Step Bases) (prodBitEncoding Raw_degreeTwoPaidWrappedReplay archivedHostLocalSlotBits)
abbrev DegreeTwoPaidWrappedReplay.Request := prodBitEncoding Save Hints
abbrev State_degreeTwoPaidWrappedReplay := boundHostStateBits
abbrev Roots_degreeTwoPaidWrappedReplay := rootRosterBits
abbrev Word_degreeTwoPaidWrappedReplay := addressedWordBits
abbrev Words_degreeTwoPaidWrappedReplay := prodBitEncoding Word_degreeTwoPaidWrappedReplay savedHostWordRosterBits
abbrev WordData := prodBitEncoding Words_degreeTwoPaidWrappedReplay (prodBitEncoding Roots_degreeTwoPaidWrappedReplay Path_degreeTwoPaidWrappedReplay)
abbrev Data_degreeTwoPaidWrappedReplay := prodBitEncoding State_degreeTwoPaidWrappedReplay WordData
abbrev DegreeTwoPaidWrappedReplay.Before := degreeTwoAddressedCyclicReplayInputBits
abbrev DegreeTwoPaidWrappedReplay.Arc := degreeTwoWrappedArcsOutputBits
abbrev OpenArc := prodBitEncoding projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)
abbrev Input_degreeTwoPaidWrappedReplay := prodBitEncoding Before Corners
abbrev DegreeTwoPaidWrappedReplay.Enter := prodBitEncoding Arc Input_degreeTwoPaidWrappedReplay
abbrev DegreeTwoPaidWrappedReplay.Fan := blackBigonStackFanOuterStateBits
abbrev DegreeTwoPaidWrappedReplay.Carry := blackBigonStackFanCarryBits
abbrev DegreeTwoPaidWrappedReplay.Mounted := degreeTwoWrappedReplayOutputBits

/-- The input of the paid wrapped replay. -/
abbrev DegreeTwoPaidWrappedReplayInput := DegreeTwoAddressedCyclicReplayInput × (List ℕ × DecoderStripPaths)
/-- The output of the paid wrapped replay. -/
abbrev DegreeTwoPaidWrappedReplayOutput := DegreeTwoWrappedReplayOutput × (List ℕ × DecoderStripPaths)
/-- The bit encoding of `DegreeTwoPaidWrappedReplayInput`. -/
abbrev degreeTwoPaidWrappedReplayInputBits : BitEncoding DegreeTwoPaidWrappedReplayInput := Input_degreeTwoPaidWrappedReplay
/-- The bit encoding of `DegreeTwoPaidWrappedReplayOutput`, as pairs of `Mounted` and `Corners`. -/
abbrev degreeTwoPaidWrappedReplayOutputBits : BitEncoding DegreeTwoPaidWrappedReplayOutput :=
    prodBitEncoding Mounted Corners

abbrev DegreeTwoPaidWrappedReplay.Result := degreeTwoPaidWrappedReplayOutputBits
abbrev DegreeTwoPaidWrappedReplay.Reply := optionBitEncoding Result

/-- Finish the selected arcs only after both root-end insertions have
been written to the common addressed state. -/
def degreeTwoPaidFromOpenedProgram : Program (DegreeTwoWrappedArcsOutput × DegreeTwoPaidWrappedReplayInput)
    (Option DegreeTwoPaidWrappedReplayOutput) Enter Reply := by
  let arc := projectFirst Arc Input_degreeTwoPaidWrappedReplay
  let data := projectSecond Arc Input_degreeTwoPaidWrappedReplay
  let before := (projectFirst Before Corners).comp data
  let oldCorners := (projectSecond Before Corners).comp data
  let request := (projectFirst Request Data_degreeTwoPaidWrappedReplay).comp before
  let entered := (projectSecond Request Data_degreeTwoPaidWrappedReplay).comp before
  let state := (projectFirst State_degreeTwoPaidWrappedReplay WordData).comp entered
  let wordsData := (projectSecond State_degreeTwoPaidWrappedReplay WordData).comp entered
  let words := (projectFirst Words_degreeTwoPaidWrappedReplay (prodBitEncoding Roots_degreeTwoPaidWrappedReplay Path_degreeTwoPaidWrappedReplay)).comp wordsData
  let table := (projectFirst Word_degreeTwoPaidWrappedReplay savedHostWordRosterBits).comp words
  let constantWord := (projectFirst N_degreeTwoPaidWrappedReplay Names).comp ((projectSecond Word_degreeTwoPaidWrappedReplay savedHostWordRosterBits).comp words)
  let rootData := (projectSecond Words_degreeTwoPaidWrappedReplay (prodBitEncoding Roots_degreeTwoPaidWrappedReplay Path_degreeTwoPaidWrappedReplay)).comp wordsData
  let roots := (projectFirst Roots_degreeTwoPaidWrappedReplay Path_degreeTwoPaidWrappedReplay).comp rootData
  let paths := (projectSecond Roots_degreeTwoPaidWrappedReplay Path_degreeTwoPaidWrappedReplay).comp rootData
  let command := (projectFirst (prodBitEncoding Step Bases) (prodBitEncoding Raw_degreeTwoPaidWrappedReplay archivedHostLocalSlotBits)).comp
    ((projectFirst Save Hints).comp request)
  let step := (projectFirst Step Bases).comp command
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let directory := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let count := (lengthFramedList N_degreeTwoPaidWrappedReplay).comp ((projectFirst Names (listBitEncoding boolBitEncoding)).comp directory)
  let clock := step.fanout (roots.fanout count)
  let opened := (projectFirst projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)).comp
    ((projectSecond N_degreeTwoPaidWrappedReplay OpenArc).comp arc)
  let start := table.fanout ((projectFirst Names Path_degreeTwoPaidWrappedReplay).comp oldCorners)
  let outer := (projectSecond Names Path_degreeTwoPaidWrappedReplay).comp oldCorners
  let folded := (projectSecond unaryNatBitEncoding Fan).comp
    (degreeTwoOpenedFanFoldProgram.comp ((clock.fanout opened).fanout (start.fanout (paths.fanout outer))))
  let current := (projectFirst blackBigonStackFanThreadBits Path_degreeTwoPaidWrappedReplay).comp folded
  let tracked := (projectSecond copyFanClockBits (optionBitEncoding Carry)).comp current
  let updated := (optionGetD Carry (([],[]),(([],[]),[]))).comp tracked
  let paid := (projectFirst (prodBitEncoding Word_degreeTwoPaidWrappedReplay Names) (prodBitEncoding Path_degreeTwoPaidWrappedReplay Names)).comp updated
  let tape := (projectSecond (prodBitEncoding Word_degreeTwoPaidWrappedReplay Names) (prodBitEncoding Path_degreeTwoPaidWrappedReplay Names)).comp updated
  let savedWords := ((projectFirst Word_degreeTwoPaidWrappedReplay Names).comp paid).fanout (constantWord.fanout
      ((projectSecond Path_degreeTwoPaidWrappedReplay Names).comp tape))
  let decoderPaths := (projectFirst Path_degreeTwoPaidWrappedReplay Names).comp tape
  let after := request.fanout (state.fanout (savedWords.fanout (roots.fanout decoderPaths)))
  let replacement := degreeTwoOpenedReplayProgram.comp (arc.fanout after)
  let newCorners := ((projectSecond Word_degreeTwoPaidWrappedReplay Names).comp paid).fanout ((projectSecond blackBigonStackFanThreadBits
      Path_degreeTwoPaidWrappedReplay).comp folded)
  let answer := (optionSome Result).comp ((arc.fanout replacement).fanout newCorners)
  exact (selectByBool Reply).comp (((optionIsSome Carry).comp tracked).fanout
    (answer.fanout (constant Enter Reply none)))

attribute [local irreducible] degreeTwoOpenedFanFoldProgram degreeTwoOpenedReplayProgram
  degreeTwoWrappedArcsAtInputProgram

/-- The old host is selected exactly once. All later operations
refer to that one emitted opening and its growing addressed state. -/
def degreeTwoPaidWrappedReplayProgram : Program DegreeTwoPaidWrappedReplayInput
    (Option DegreeTwoPaidWrappedReplayOutput)
    Input_degreeTwoPaidWrappedReplay Reply := by
  let opened := degreeTwoWrappedArcsAtInputProgram.comp (projectFirst Before Corners)
  let arc := (optionGetD Arc (0,([],[],[],[]),[],[])).comp opened
  let next := degreeTwoPaidFromOpenedProgram.comp (arc.fanout (Program.identity Input_degreeTwoPaidWrappedReplay))
  exact (selectByBool Reply).comp (((optionIsSome Arc).comp opened).fanout
    (next.fanout (constant Input_degreeTwoPaidWrappedReplay Reply none)))

attribute [local irreducible] degreeTwoPaidFromOpenedProgram

end SymPlGH.Record
