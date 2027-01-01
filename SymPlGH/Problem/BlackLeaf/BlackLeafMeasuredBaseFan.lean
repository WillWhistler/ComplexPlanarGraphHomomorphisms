module

public import SymPlGH.Problem.BlackLeaf.BlackLeafBaseFanOrders
public import SymPlGH.Problem.BlackBigon.BlackBigonFanBudgetProgram
public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenBaseFan

/-!
# Measure the surviving fan on the paid black-leaf response

The second stack supplies its root-end order and the number of
visits. The original clock supplies the physical arms. The same
prepared frame is read by the allowance and the capped replay.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafMeasuredBaseFan := natBitEncoding
abbrev Names_blackLeafMeasuredBaseFan := listBitEncoding N_blackLeafMeasuredBaseFan
abbrev BlackLeafMeasuredBaseFan.Mark := liveHostProjectorMarkBits
open BlackLeafMeasuredBaseFan
abbrev BlackLeafMeasuredBaseFan.Step := fieldedCheckerboardStepBits
abbrev Roots_blackLeafMeasuredBaseFan := rootRosterBits
abbrev BlackLeafMeasuredBaseFan.Clock := prodBitEncoding Step (prodBitEncoding Roots_blackLeafMeasuredBaseFan N_blackLeafMeasuredBaseFan)
abbrev BlackLeafMeasuredBaseFan.Graft := blackLeafFrozenGraftOutputBits
abbrev BlackLeafMeasuredBaseFan.Stack := blackLeafFrozenStackInputBits
abbrev BlackLeafMeasuredBaseFan.Measured := prodBitEncoding Stack Names_blackLeafMeasuredBaseFan
abbrev Input_blackLeafMeasuredBaseFan := prodBitEncoding Graft Measured
abbrev BlackLeafMeasuredBaseFan.Outer := blackBigonStackFanOuterStateBits
abbrev BlackLeafMeasuredBaseFan.Caps := unaryNatBitEncoding
abbrev BlackLeafMeasuredBaseFan.Receipt := blackBigonStackReplayOutputBits
private abbrev Orders := listBitEncoding (listBitEncoding boolBitEncoding)
abbrev BlackLeafMeasuredBaseFan.Commands := listBitEncoding blackBigonStackFanCommandBits
abbrev BlackLeafMeasuredBaseFan.Frame := prodBitEncoding Outer Commands

/-- The input of the measured base fan. -/
abbrev BlackLeafMeasuredBaseFanInput := BlackLeafFrozenStackInput × List ℕ
/-- The bit encoding of `BlackLeafMeasuredBaseFanInput`. -/
abbrev blackLeafMeasuredBaseFanInputBits : BitEncoding BlackLeafMeasuredBaseFanInput := Measured

def measuredBaseFanFrame : Program (BlackLeafFrozenGraftOutput × BlackLeafMeasuredBaseFanInput)
    (BlackBigonStackFanOuterState × List BlackBigonStackFanCommand) Input_blackLeafMeasuredBaseFan Frame := by
  let out := projectFirst Graft Measured
  let parameters := projectSecond Graft Measured
  let corners := (projectSecond Stack Names_blackLeafMeasuredBaseFan).comp parameters
  let source := (projectFirst Stack Names_blackLeafMeasuredBaseFan).comp parameters
  let paid := (projectFirst blackLeafStackRuntimeOutputBits
      (prodBitEncoding Roots_blackLeafMeasuredBaseFan blackLeafResolvedFreezeOutputBits)).comp out
  let opened := (projectFirst blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp paid
  let receipt := (projectFirst Receipt blackBigonStackRetainedArcBits).comp opened
  let order := blackLeafBaseFanOrdersProgram.comp (receipt.fanout corners)
  let measured : Program _ _ Input_blackLeafMeasuredBaseFan blackLeafFrozenBaseFanInputBits :=
    source.fanout (corners.fanout ((constant Input_blackLeafMeasuredBaseFan Caps 0).fanout order))
  let unpacked := blackLeafBaseFanInputProgram.comp (out.fanout measured)
  exact (((projectSecond Caps Outer).comp (projectFirst (prodBitEncoding Caps Outer) Commands)).fanout
    (projectSecond (prodBitEncoding Caps Outer) Commands)).comp unpacked

attribute [local irreducible] blackLeafBaseFanInputProgram blackLeafBaseFanOrdersProgram
  blackLeafBaseFanCommandsProgram blackBigonStackFanOuterFoldProgram blackBigonProjectedMarksProgram
  blackBigonOneStripFanProgram blackBigonFanBudgetProgram blackLeafFrozenGraftProgram

def budgetFromBaseFrame : Program (BlackBigonStackFanOuterState × List BlackBigonStackFanCommand)
    ℕ Frame Caps := by
  let state := projectFirst Outer Commands
  let commands := projectSecond Outer Commands
  let thread := (projectFirst blackBigonStackFanThreadBits decoderStripPathsBits).comp state
  let clock := (projectFirst Clock (optionBitEncoding blackBigonStackFanCarryBits)).comp thread
  let step := (projectFirst Step (prodBitEncoding Roots_blackLeafMeasuredBaseFan N_blackLeafMeasuredBaseFan)).comp clock
  let rootAndFresh := (projectSecond Step (prodBitEncoding Roots_blackLeafMeasuredBaseFan N_blackLeafMeasuredBaseFan)).comp clock
  let mark := (projectSecond Mark Mark).comp (blackBigonProjectedMarksProgram.comp step)
  let arms := blackBigonOneStripFanProgram.comp
    ((mark.fanout ((projectFirst Roots_blackLeafMeasuredBaseFan N_blackLeafMeasuredBaseFan).comp rootAndFresh)).fanout
        (step.fanout ((projectSecond Roots_blackLeafMeasuredBaseFan N_blackLeafMeasuredBaseFan).comp rootAndFresh)))
  exact blackBigonFanBudgetProgram.comp (state.fanout (commands.fanout arms))

def replayMeasuredBaseFan : Program (BlackLeafFrozenGraftOutput × BlackLeafMeasuredBaseFanInput)
    (ℕ × BlackBigonStackFanOuterState) Input_blackLeafMeasuredBaseFan (prodBitEncoding Caps Outer) :=
  (blackBigonStackFanOuterFoldProgram.comp
    ((budgetFromBaseFrame.fanout (projectFirst Outer Commands)).fanout (projectSecond Outer Commands))).comp
    measuredBaseFanFrame

/-- Use the original paid graft exactly once, with the base
orders and unary prefix allowance filled from that response. -/
def blackLeafMeasuredBaseFanProgram : Program BlackLeafMeasuredBaseFanInput (Option BlackLeafFrozenBaseFanOutput)
    Measured (optionBitEncoding blackLeafFrozenBaseFanOutputBits) :=
  (mapOptionWithRetained replayMeasuredBaseFan default).comp
    ((blackLeafFrozenGraftProgram.comp (projectFirst Stack Names_blackLeafMeasuredBaseFan)).fanout (Program.identity Measured))

end SymPlGH.Record
