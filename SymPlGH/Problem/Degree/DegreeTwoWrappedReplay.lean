module

public import SymPlGH.Problem.Degree.DegreeTwoWrappedArcs
public import SymPlGH.Problem.Degree.DegreeTwoCyclicPaidReplay
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Write the measured M2 intervals using the opened strip registry

The moved middle becomes the one new saved owner. Its addressed
word is compiled with the aliases emitted when opening both
controls. The selected live row keeps the exact exterior tape.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.TwoSorted

abbrev N_degreeTwoWrappedReplay := natBitEncoding
abbrev DegreeTwoWrappedReplay.Names := listBitEncoding N_degreeTwoWrappedReplay
open DegreeTwoWrappedReplay
abbrev DegreeTwoWrappedReplay.Token := projectedHostTokenBits
abbrev DegreeTwoWrappedReplay.Tape := listBitEncoding Token
abbrev Row_degreeTwoWrappedReplay := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_degreeTwoWrappedReplay := listBitEncoding Row_degreeTwoWrappedReplay
abbrev Raw_degreeTwoWrappedReplay := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoWrappedReplay.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoWrappedReplay.Layout := archivedHostLocalSlotBits
abbrev DegreeTwoWrappedReplay.Bases := prodBitEncoding Rows_degreeTwoWrappedReplay Rows_degreeTwoWrappedReplay
abbrev DegreeTwoWrappedReplay.Clock := prodBitEncoding Step Bases
abbrev DegreeTwoWrappedReplay.Save := prodBitEncoding Clock (prodBitEncoding Raw_degreeTwoWrappedReplay Layout)
abbrev DegreeTwoWrappedReplay.Hints := listBitEncoding unitBitEncoding
abbrev DegreeTwoWrappedReplay.Old := prodBitEncoding Save Hints
abbrev Roots_degreeTwoWrappedReplay := rootRosterBits
abbrev DegreeTwoWrappedReplay.Paths := decoderStripPathsBits
abbrev W_degreeTwoWrappedReplay := addressedWordBits
abbrev DegreeTwoWrappedReplay.Roster := savedHostWordRosterBits
abbrev Words_degreeTwoWrappedReplay := prodBitEncoding W_degreeTwoWrappedReplay Roster
abbrev DegreeTwoWrappedReplay.WordInput := prodBitEncoding Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)
abbrev State_degreeTwoWrappedReplay := boundHostStateBits
abbrev DegreeTwoWrappedReplay.Before := prodBitEncoding State_degreeTwoWrappedReplay WordInput
abbrev Input_degreeTwoWrappedReplay := prodBitEncoding Old Before
abbrev DegreeTwoWrappedReplay.Arc := degreeTwoWrappedArcsOutputBits
abbrev DegreeTwoWrappedReplay.Archive := prodBitEncoding Raw_degreeTwoWrappedReplay Rows_degreeTwoWrappedReplay
abbrev DegreeTwoWrappedReplay.Written := prodBitEncoding (prodBitEncoding N_degreeTwoWrappedReplay Archive) Rows_degreeTwoWrappedReplay
abbrev DegreeTwoWrappedReplay.Replay := prodBitEncoding State_degreeTwoWrappedReplay
  (prodBitEncoding (prodBitEncoding W_degreeTwoWrappedReplay N_degreeTwoWrappedReplay) (prodBitEncoding Paths Names))
abbrev DegreeTwoWrappedReplay.Result := prodBitEncoding Written Replay
abbrev DegreeTwoWrappedReplay.Command := prodBitEncoding Arc Input_degreeTwoWrappedReplay

/-- The output of the wrapped replay. -/
abbrev DegreeTwoWrappedReplayOutput := DegreeTwoWrappedArcsOutput ×
    (DegreeTwoProjectedWriteResult × DegreeTwoCyclicReplayOutput)

/-- The bit encoding of `DegreeTwoWrappedReplayOutput`, as pairs of `Arc` and `Result`. -/
abbrev degreeTwoWrappedReplayOutputBits : BitEncoding DegreeTwoWrappedReplayOutput := prodBitEncoding Arc Result

/-- The bit encoding of `DegreeTwoAddressedCyclicReplayInput`. -/
abbrev degreeTwoAddressedCyclicReplayInputBits : BitEncoding DegreeTwoAddressedCyclicReplayInput := Input_degreeTwoWrappedReplay

/-- Install the emitted arcs and bind the saved word in the supplied
word table and strip registry. -/
def degreeTwoOpenedReplayProgram : Program (DegreeTwoWrappedArcsOutput × DegreeTwoAddressedCyclicReplayInput)
    (DegreeTwoProjectedWriteResult × DegreeTwoCyclicReplayOutput) Command Result := by
  let receipt := projectFirst Arc Input_degreeTwoWrappedReplay
  let source := projectSecond Arc Input_degreeTwoWrappedReplay
  let request := (projectFirst Old Before).comp source
  let old := (projectSecond Old Before).comp source
  let state := (projectFirst State_degreeTwoWrappedReplay WordInput).comp old
  let data := (projectSecond State_degreeTwoWrappedReplay WordInput).comp old
  let words := (projectFirst Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)).comp data
  let rootsPaths := (projectSecond Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)).comp data
  let savedInput := (projectFirst Save Hints).comp request
  let hints := (projectSecond Save Hints).comp request
  let clock := (projectFirst Clock (prodBitEncoding Raw_degreeTwoWrappedReplay Layout)).comp savedInput
  let banks := (projectSecond Step Bases).comp clock
  let step := (projectFirst Step Bases).comp clock
  let keep := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let raw := ((projectFirst Raw_degreeTwoWrappedReplay Layout).comp (projectSecond Clock (prodBitEncoding Raw_degreeTwoWrappedReplay Layout))).comp savedInput
  let centre := ((projectSecond Raw_degreeTwoWrappedReplay Layout).comp (projectSecond Clock (prodBitEncoding Raw_degreeTwoWrappedReplay Layout))).comp savedInput
  let openArc := prodBitEncoding projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)
  let index := (projectFirst N_degreeTwoWrappedReplay openArc).comp receipt
  let opened := (projectSecond N_degreeTwoWrappedReplay openArc).comp receipt
  let visit := listBitEncoding (prodBitEncoding N_degreeTwoWrappedReplay N_degreeTwoWrappedReplay)
  let arcs := (projectSecond projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)).comp opened
  let front := (projectFirst Tape Tape).comp arcs
  let rear := (projectSecond Tape Tape).comp arcs
  let outer := (mapFramedList (sumInl Token N_degreeTwoWrappedReplay)).comp rear
  let hosts := ((constant Command Rows_degreeTwoWrappedReplay []).fanout ((singletonFramedList Row_degreeTwoWrappedReplay).comp outer)).fanout
    (constant Command (prodBitEncoding Row_degreeTwoWrappedReplay Row_degreeTwoWrappedReplay) ([],[]))
  let written := degreeTwoProjectedWriteProgram.comp
    (((raw.fanout ((projectFirst Rows_degreeTwoWrappedReplay Rows_degreeTwoWrappedReplay).comp banks)).fanout (centre.fanout front)).fanout
      (((projectSecond Rows_degreeTwoWrappedReplay Rows_degreeTwoWrappedReplay).comp banks).fanout (index.fanout ((keep.fanout hints).fanout hosts))))
  let paid := state.fanout (words.fanout rootsPaths)
  let handoff := (step.fanout (index.fanout outer)).fanout paid
  let replayInput := prodBitEncoding (prodBitEncoding Step (prodBitEncoding N_degreeTwoWrappedReplay Row_degreeTwoWrappedReplay)) Before
  exact ((projectFirst Written replayInput).fanout
    degreeTwoCyclicSavedAndBoundProgram).comp (written.fanout handoff)

attribute [local irreducible] degreeTwoWrappedArcsProgram degreeTwoProjectedWriteProgram
  degreeTwoCyclicSavedAndBoundProgram degreeTwoStepFollowingHostProgram

def finishWrappedM2 : Program (DegreeTwoWrappedArcsOutput × DegreeTwoAddressedCyclicReplayInput)
    (DegreeTwoProjectedWriteResult × DegreeTwoCyclicReplayOutput) Command Result := by
  let arc := projectFirst Arc Input_degreeTwoWrappedReplay
  let old := projectSecond Arc Input_degreeTwoWrappedReplay
  let request := (projectFirst Old Before).comp old
  let before := (projectSecond Old Before).comp old
  let state := (projectFirst State_degreeTwoWrappedReplay WordInput).comp before
  let data := (projectSecond State_degreeTwoWrappedReplay WordInput).comp before
  let words := (projectFirst Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)).comp data
  let rootsPaths := (projectSecond Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)).comp data
  let visit := listBitEncoding (prodBitEncoding N_degreeTwoWrappedReplay N_degreeTwoWrappedReplay)
  let aliases := prodBitEncoding Tape (prodBitEncoding visit visit)
  let opened := (projectFirst projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape)).comp
    ((projectSecond N_degreeTwoWrappedReplay (prodBitEncoding projectedCornerPairOpenOutputBits (prodBitEncoding Tape Tape))).comp arc)
  let registry := (projectFirst Names aliases).comp opened
  let table := (projectFirst W_degreeTwoWrappedReplay Roster).comp words
  let constantWord := (projectFirst N_degreeTwoWrappedReplay Names).comp ((projectSecond W_degreeTwoWrappedReplay Roster).comp words)
  let expanded := table.fanout (constantWord.fanout registry)
  exact degreeTwoOpenedReplayProgram.comp (arc.fanout (request.fanout (state.fanout (expanded.fanout rootsPaths))))

attribute [local irreducible] degreeTwoOpenedReplayProgram

/-- Read the two arcs using the strip registry at the entering clock. -/
def degreeTwoWrappedArcsAtInputProgram : Program DegreeTwoAddressedCyclicReplayInput (Option DegreeTwoWrappedArcsOutput)
    Input_degreeTwoWrappedReplay (optionBitEncoding Arc) := by
  let action := projectFirst Old Before
  let clock := (projectFirst Clock (prodBitEncoding Raw_degreeTwoWrappedReplay Layout)).comp ((projectFirst Save Hints).comp action)
  let word := ((projectFirst Words_degreeTwoWrappedReplay (prodBitEncoding Roots_degreeTwoWrappedReplay Paths)).comp (projectSecond State_degreeTwoWrappedReplay WordInput)).comp
    (projectSecond Old Before)
  let registry := (projectSecond N_degreeTwoWrappedReplay Names).comp ((projectSecond W_degreeTwoWrappedReplay Roster).comp word)
  exact degreeTwoWrappedArcsProgram.comp (clock.fanout registry)

/-- The archive placement and the word payment use one opened
host and one fresh retirement owner. -/
def degreeTwoWrappedReplayProgram : Program DegreeTwoAddressedCyclicReplayInput (Option DegreeTwoWrappedReplayOutput)
    Input_degreeTwoWrappedReplay (optionBitEncoding degreeTwoWrappedReplayOutputBits) :=
  (mapOptionWithRetained finishWrappedM2 (0,([],[],[],[]),[],[])).comp
    (degreeTwoWrappedArcsAtInputProgram.fanout (Program.identity Input_degreeTwoWrappedReplay))

end SymPlGH.Record
