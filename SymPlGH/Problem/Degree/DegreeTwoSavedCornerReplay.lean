module

public import SymPlGH.Problem.Degree.DegreeTwoPaidWrappedReplay
public import SymPlGH.Problem.Degree.DegreeTwoDecoratedStripFan

/-!
# Move the saved word through the live corner legs

The live corner legs and the decoder legs are read from one old
decorated COPY contour. The corner path begins with the saved
word at the root end. The joined root retains the original flags.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_degreeTwoSavedCornerReplay := natBitEncoding
abbrev DegreeTwoSavedCornerReplay.Names := listBitEncoding N_degreeTwoSavedCornerReplay
open DegreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Step := fieldedCheckerboardStepBits
abbrev Root_degreeTwoSavedCornerReplay := rootRosterBits
abbrev Path_degreeTwoSavedCornerReplay := decoderStripPathsBits
abbrev Word_degreeTwoSavedCornerReplay := addressedWordBits
abbrev Cut_degreeTwoSavedCornerReplay := prodBitEncoding Step Root_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Outer := prodBitEncoding Names Path_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.WordState := prodBitEncoding Word_degreeTwoSavedCornerReplay N_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Save := prodBitEncoding WordState (prodBitEncoding Path_degreeTwoSavedCornerReplay Names)
abbrev DegreeTwoSavedCornerReplay.Corner := prodBitEncoding Cut_degreeTwoSavedCornerReplay (prodBitEncoding Outer Save)

/-- Read the live geometric flags in the same order as the
actual saved word's mixed COPY traversal. -/
def degreeTwoSavedCornerFanProgram : Program (FieldedCheckerboardStep × RootRoster)
    (List ℕ) Cut_degreeTwoSavedCornerReplay Names :=
  let live := (ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not).comp (projectFirst boolBitEncoding N_degreeTwoSavedCornerReplay)
  let names := mapFramedList (projectSecond boolBitEncoding N_degreeTwoSavedCornerReplay)
  names.comp ((filterFramedList live).comp degreeTwoDecoratedVisitsProgram)

/-- The input of the saved corner replay. -/
abbrev DegreeTwoSavedCornerReplayInput := (FieldedCheckerboardStep × RootRoster) ×
  ((List ℕ × DecoderStripPaths) × ((AddressedWord × ℕ) × (DecoderStripPaths × List ℕ)))

/-- The saved archive already supplied the word and its decoder
visits. Use exactly that handle when writing the corner paths
and the corner word table. -/
def degreeTwoSavedCornerReplayProgram :
    Program DegreeTwoSavedCornerReplayInput (BlackBigonStackFanCarry × DecoderStripPaths)
      Corner (prodBitEncoding blackBigonStackFanCarryBits Path_degreeTwoSavedCornerReplay) := by
  let geometry := projectFirst Cut_degreeTwoSavedCornerReplay (prodBitEncoding Outer Save)
  let prior := projectSecond Cut_degreeTwoSavedCornerReplay (prodBitEncoding Outer Save)
  let corners := (projectFirst Outer Save).comp prior
  let saved := (projectSecond Outer Save).comp prior
  let table := (projectFirst Word_degreeTwoSavedCornerReplay N_degreeTwoSavedCornerReplay).comp ((projectFirst WordState (prodBitEncoding Path_degreeTwoSavedCornerReplay Names)).comp saved)
  let middle := (projectSecond Word_degreeTwoSavedCornerReplay N_degreeTwoSavedCornerReplay).comp ((projectFirst WordState (prodBitEncoding Path_degreeTwoSavedCornerReplay Names)).comp saved)
  let paths := (projectSecond WordState (prodBitEncoding Path_degreeTwoSavedCornerReplay Names)).comp saved
  let fan := degreeTwoSavedCornerFanProgram.comp geometry
  let order := constant Corner (listBitEncoding boolBitEncoding) []
  let words := cornerFanStripReplayProgram.comp
    ((table.fanout ((projectFirst Names Path_degreeTwoSavedCornerReplay).comp corners)).fanout (fan.fanout (middle.fanout order)))
  let register := registerCopyFanStripsProgram.comp ((middle.fanout fan).fanout paths)
  let oldOuter := (projectSecond Names Path_degreeTwoSavedCornerReplay).comp corners
  let visits := (projectSecond (prodBitEncoding Path_degreeTwoSavedCornerReplay Names) (listBitEncoding (prodBitEncoding N_degreeTwoSavedCornerReplay N_degreeTwoSavedCornerReplay))).comp register
  let nextOuter := blackBigonFanOuterPathsProgram.comp ((oldOuter.fanout order).fanout visits)
  let strips := (projectFirst (prodBitEncoding Path_degreeTwoSavedCornerReplay Names) (listBitEncoding (prodBitEncoding N_degreeTwoSavedCornerReplay N_degreeTwoSavedCornerReplay))).comp register
  exact (words.fanout strips).fanout nextOuter

attribute [local irreducible] degreeTwoSavedCornerFanProgram cornerFanStripReplayProgram
  registerCopyFanStripsProgram blackBigonFanOuterPathsProgram degreeTwoPaidWrappedReplayProgram

abbrev DegreeTwoSavedCornerReplay.Before := degreeTwoPaidWrappedReplayInputBits
abbrev DegreeTwoSavedCornerReplay.Paid := degreeTwoPaidWrappedReplayOutputBits
abbrev DegreeTwoSavedCornerReplay.Live := prodBitEncoding blackBigonStackFanCarryBits Path_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Final := prodBitEncoding Root_degreeTwoSavedCornerReplay Live

/-- The output of the paid root replay. -/
abbrev DegreeTwoPaidRootReplayOutput :=
  DegreeTwoPaidWrappedReplayOutput × (RootRoster × (BlackBigonStackFanCarry × DecoderStripPaths))

abbrev Rows_degreeTwoSavedCornerReplay := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev Raw_degreeTwoSavedCornerReplay := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev DegreeTwoSavedCornerReplay.Clock := prodBitEncoding Step (prodBitEncoding Rows_degreeTwoSavedCornerReplay Rows_degreeTwoSavedCornerReplay)
abbrev DegreeTwoSavedCornerReplay.Write := prodBitEncoding Clock (prodBitEncoding Raw_degreeTwoSavedCornerReplay archivedHostLocalSlotBits)
abbrev DegreeTwoSavedCornerReplay.Request := prodBitEncoding Write (listBitEncoding unitBitEncoding)
abbrev Record_degreeTwoSavedCornerReplay := prodBitEncoding Word_degreeTwoSavedCornerReplay savedHostWordRosterBits
abbrev RootPaths := prodBitEncoding Root_degreeTwoSavedCornerReplay Path_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Stored := prodBitEncoding boundHostStateBits (prodBitEncoding Record_degreeTwoSavedCornerReplay RootPaths)
abbrev DegreeTwoSavedCornerReplay.Written := prodBitEncoding (prodBitEncoding N_degreeTwoSavedCornerReplay (prodBitEncoding Raw_degreeTwoSavedCornerReplay Rows_degreeTwoSavedCornerReplay)) Rows_degreeTwoSavedCornerReplay
abbrev DegreeTwoSavedCornerReplay.Saved := prodBitEncoding boundHostStateBits Save

def degreeTwoFinishSavedFanProgram :
    Program (DegreeTwoPaidWrappedReplayOutput × DegreeTwoPaidWrappedReplayInput)
      (RootRoster × (BlackBigonStackFanCarry × DecoderStripPaths)) (prodBitEncoding Paid Before) Final := by
  let prior := projectSecond Paid Before
  let replay := projectFirst Paid Before
  let input := (projectFirst degreeTwoAddressedCyclicReplayInputBits Outer).comp prior
  let request := (projectFirst Request Stored).comp input
  let stored := (projectSecond Request Stored).comp input
  let clock := (projectFirst Clock (prodBitEncoding Raw_degreeTwoSavedCornerReplay archivedHostLocalSlotBits)).comp
    ((projectFirst Write (listBitEncoding unitBitEncoding)).comp request)
  let step := (projectFirst Step (prodBitEncoding Rows_degreeTwoSavedCornerReplay Rows_degreeTwoSavedCornerReplay)).comp clock
  let roots := (projectFirst Root_degreeTwoSavedCornerReplay Path_degreeTwoSavedCornerReplay).comp ((projectSecond Record_degreeTwoSavedCornerReplay RootPaths).comp
    ((projectSecond boundHostStateBits (prodBitEncoding Record_degreeTwoSavedCornerReplay RootPaths)).comp stored))
  let cut := step.fanout roots
  let mounted := (projectFirst degreeTwoWrappedReplayOutputBits Outer).comp replay
  let corners := (projectSecond degreeTwoWrappedReplayOutputBits Outer).comp replay
  let saved := (projectSecond boundHostStateBits Save).comp ((projectSecond Written Saved).comp
    ((projectSecond degreeTwoWrappedArcsOutputBits (prodBitEncoding Written Saved)).comp mounted))
  let carried := degreeTwoSavedCornerReplayProgram.comp (cut.fanout (corners.fanout saved))
  let joined := (projectSecond (listBitEncoding physicalRootPortBits) Root_degreeTwoSavedCornerReplay).comp
    (degreeTwoStepRootRosterProgram.comp cut)
  exact joined.fanout carried

/-- The numbered wrapped move completes both banks and the saved
word. Install the live corner legs and splice the same old roots
before the resulting paid state leaves the cut. -/
def degreeTwoPaidRootReplayProgram :
    Program DegreeTwoPaidWrappedReplayInput (Option DegreeTwoPaidRootReplayOutput)
      Before (optionBitEncoding (prodBitEncoding Paid Final)) :=
  (mapOptionWithRetained degreeTwoFinishSavedFanProgram default).comp
    (degreeTwoPaidWrappedReplayProgram.fanout (Program.identity Before))

attribute [local irreducible] degreeTwoSavedCornerReplayProgram degreeTwoStepRootRosterProgram

end SymPlGH.Record
