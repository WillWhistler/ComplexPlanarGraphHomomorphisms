module

public import SymPlGH.Problem.BlackBigon.BlackBigonOneStripReplay
public import SymPlGH.Complexity.Structured.FramedListFilter

/-!
# Select the black-host replay from the original control paths

The path read chooses the bare replay or opens the original one-strip
control. A strip receipt locates both visits of the same paid packet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonSeamReplay := natBitEncoding
abbrev B_blackBigonSeamReplay := boolBitEncoding
abbrev BlackBigonSeamReplay.Tape := listBitEncoding projectedHostTokenBits
open BlackBigonSeamReplay
abbrev BlackBigonSeamReplay.Mark := liveHostProjectorMarkBits
abbrev BlackBigonSeamReplay.Steps := listBitEncoding projectedHostCornerStepBits
private abbrev Path := prodBitEncoding N_blackBigonSeamReplay Steps
abbrev BlackBigonSeamReplay.Request := prodBitEncoding Mark Tape
abbrev Input_blackBigonSeamReplay := blackBigonProjectedReplayInputBits
abbrev Base_blackBigonSeamReplay := blackBigonProjectedReplayOutputBits
abbrev BlackBigonSeamReplay.Strip := prodBitEncoding (listBitEncoding N_blackBigonSeamReplay) (prodBitEncoding N_blackBigonSeamReplay (prodBitEncoding N_blackBigonSeamReplay N_blackBigonSeamReplay))

/-- The original wrapped flag, the replay registry, and the
source and two visit numerals in that registry. -/
abbrev BlackBigonStripReceipt := LiveHostProjectorMark × (List ℕ × (ℕ × (ℕ × ℕ)))

/-- The bit encoding of `BlackBigonStripReceipt`, as pairs of `Mark` and `Strip`. -/
abbrev blackBigonStripReceiptBits : BitEncoding BlackBigonStripReceipt := prodBitEncoding Mark Strip

/-- The output of the seam replay. -/
abbrev BlackBigonSeamReplayOutput := BlackBigonProjectedReplayOutput × Option BlackBigonStripReceipt

/-- The bit encoding of `BlackBigonSeamReplayOutput`. -/
abbrev blackBigonSeamReplayOutputBits : BitEncoding BlackBigonSeamReplayOutput :=
  prodBitEncoding Base_blackBigonSeamReplay (optionBitEncoding blackBigonStripReceiptBits)

abbrev Output_blackBigonSeamReplay := optionBitEncoding blackBigonSeamReplayOutputBits

def isStripStep : Program ProjectedHostCornerStep Bool projectedHostCornerStepBits B_blackBigonSeamReplay :=
  twoWaySumProgram (constant N_blackBigonSeamReplay B_blackBigonSeamReplay true) (constant (prodBitEncoding B_blackBigonSeamReplay N_blackBigonSeamReplay) B_blackBigonSeamReplay false)

/-- The unavailable-path value is outside each supported depth. -/
def stripDepthProgram : Program (LiveHostProjectorMark × List ProjectedHostToken) ℕ Request N_blackBigonSeamReplay :=
  let count := (lengthFramedList projectedHostCornerStepBits).comp
    ((filterFramedList isStripStep).comp (projectSecond N_blackBigonSeamReplay Steps))
  (optionGetD N_blackBigonSeamReplay 2).comp ((mapOptionProgram count (0,[])).comp projectedHostCornerLookupProgram)

def replayAtWrappedFlag (mark : Program BlackBigonProjectedReplayInput LiveHostProjectorMark Input_blackBigonSeamReplay Mark) :
    Program BlackBigonProjectedReplayInput (Option BlackBigonSeamReplayOutput) Input_blackBigonSeamReplay Output_blackBigonSeamReplay := by
  let words := projectFirst
    (prodBitEncoding groupedWordStateBits (prodBitEncoding (listBitEncoding N_blackBigonSeamReplay) (listBitEncoding N_blackBigonSeamReplay)))
    (prodBitEncoding fieldedCheckerboardStepBits Tape)
  let host := projectSecond
    (prodBitEncoding groupedWordStateBits (prodBitEncoding (listBitEncoding N_blackBigonSeamReplay) (listBitEncoding N_blackBigonSeamReplay)))
    (prodBitEncoding fieldedCheckerboardStepBits Tape)
  let step := (projectFirst fieldedCheckerboardStepBits Tape).comp host
  let tape := (projectSecond fieldedCheckerboardStepBits Tape).comp host
  let data := prodBitEncoding Base_blackBigonSeamReplay Strip
  let replay := blackBigonOneStripReplayProgram.comp (words.fanout (step.fanout (mark.fanout tape)))
  let payload := (optionGetD data (.empty,[],0,0,0)).comp replay
  let seam := (optionSome blackBigonStripReceiptBits).comp (mark.fanout ((projectSecond Base_blackBigonSeamReplay Strip).comp payload))
  let result := (optionSome blackBigonSeamReplayOutputBits).comp
    (((projectFirst Base_blackBigonSeamReplay Strip).comp payload).fanout seam)
  exact (selectByBool Output_blackBigonSeamReplay).comp (((optionIsSome data).comp replay).fanout
    (result.fanout (constant Input_blackBigonSeamReplay Output_blackBigonSeamReplay none)))

attribute [local irreducible] blackBigonOneStripReplayProgram leftBasedBlackBigonProjectedReplayProgram

/-- Route the actual path depths 0/0, 1/0 and 0/1 to the three
supported replays of the same selected projected host. -/
def blackBigonSeamReplayProgram :
    Program BlackBigonProjectedReplayInput (Option BlackBigonSeamReplayOutput) Input_blackBigonSeamReplay Output_blackBigonSeamReplay := by
  let words := prodBitEncoding groupedWordStateBits (prodBitEncoding (listBitEncoding N_blackBigonSeamReplay) (listBitEncoding N_blackBigonSeamReplay))
  let host := projectSecond words (prodBitEncoding fieldedCheckerboardStepBits Tape)
  let step := (projectFirst fieldedCheckerboardStepBits Tape).comp host
  let tape := (projectSecond fieldedCheckerboardStepBits Tape).comp host
  let marks := blackBigonProjectedMarksProgram.comp step
  let first := (projectFirst Mark Mark).comp marks
  let second := (projectSecond Mark Mark).comp marks
  let depth (mark : Program BlackBigonProjectedReplayInput LiveHostProjectorMark Input_blackBigonSeamReplay Mark) :=
    stripDepthProgram.comp (mark.fanout tape)
  let firstDepth := depth first
  let secondDepth := depth second
  let atDepth (depth : Program BlackBigonProjectedReplayInput ℕ Input_blackBigonSeamReplay N_blackBigonSeamReplay) (size : ℕ) :=
    equal.comp (depth.fanout (constant Input_blackBigonSeamReplay N_blackBigonSeamReplay size))
  let supported (a b : ℕ) :=
    (ofFiniteDomain (prodBitEncoding B_blackBigonSeamReplay B_blackBigonSeamReplay) B_blackBigonSeamReplay (fun p => p.1 && p.2)).comp
      ((atDepth firstDepth a).fanout (atDepth secondDepth b))
  let bare := (mapOptionProgram ((Program.identity Base_blackBigonSeamReplay).fanout
      (constant Base_blackBigonSeamReplay (optionBitEncoding blackBigonStripReceiptBits) none))
    BlackBigonProjectedReplayOutput.empty).comp leftBasedBlackBigonProjectedReplayProgram
  let firstWrapped := replayAtWrappedFlag first
  let secondWrapped := replayAtWrappedFlag second
  let absent := constant Input_blackBigonSeamReplay Output_blackBigonSeamReplay none
  let onSecond := (selectByBool Output_blackBigonSeamReplay).comp ((supported 0 1).fanout (secondWrapped.fanout absent))
  let onFirst := (selectByBool Output_blackBigonSeamReplay).comp ((supported 1 0).fanout (firstWrapped.fanout onSecond))
  exact (selectByBool Output_blackBigonSeamReplay).comp ((supported 0 0).fanout (bare.fanout onFirst))

attribute [local irreducible] stripDepthProgram replayAtWrappedFlag blackBigonProjectedMarksProgram

attribute [local irreducible] blackBigonSeamReplayProgram

end SymPlGH.Record
