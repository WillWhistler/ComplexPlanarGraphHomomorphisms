module

public import SymPlGH.Problem.BlackBigon.BlackBigonSeamFanReplay

/-!
# Read the fan from the replay of the selected projected host

The returned host group addresses remain in the shared word
prefix. An emitted seam supplies the original frame and registry
for the fan writer, before the numbered roots are changed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackBigonSeamWithFans := natBitEncoding
abbrev BlackBigonSeamWithFans.Names := listBitEncoding N_blackBigonSeamWithFans
open BlackBigonSeamWithFans
abbrev BlackBigonSeamWithFans.Orders := listBitEncoding boolBitEncoding
abbrev BlackBigonSeamWithFans.Tape := listBitEncoding projectedHostTokenBits
abbrev BlackBigonSeamWithFans.Step := fieldedCheckerboardStepBits
abbrev Roots_blackBigonSeamWithFans := prodBitEncoding rootRosterBits N_blackBigonSeamWithFans
abbrev Dec := prodBitEncoding decoderStripPathsBits Orders
abbrev BlackBigonSeamWithFans.Frame := prodBitEncoding Roots_blackBigonSeamWithFans (prodBitEncoding Names Dec)
abbrev BlackBigonSeamWithFans.Replay := blackBigonProjectedReplayInputBits
abbrev Input_blackBigonSeamWithFans := prodBitEncoding Replay Frame
abbrev Base_blackBigonSeamWithFans := blackBigonSeamReplayOutputBits
abbrev BlackBigonSeamWithFans.Receipt := blackBigonStripReceiptBits
abbrev BlackBigonSeamWithFans.Fans := optionBitEncoding blackBigonSeamFanReplayOutputBits
abbrev Output_blackBigonSeamWithFans := optionBitEncoding (prodBitEncoding Base_blackBigonSeamWithFans Fans)

/-- The input of the seam replay with fans. -/
abbrev BlackBigonSeamWithFansInput := BlackBigonProjectedReplayInput ×
  ((RootRoster × ℕ) × (List ℕ × (DecoderStripPaths × List Bool)))

/-- Extend the selected replay's own word table. The original
grouped handles and seam receipt stay available to the clock. -/
def blackBigonSeamWithFansProgram : Program BlackBigonSeamWithFansInput
    (Option (BlackBigonSeamReplayOutput × Option BlackBigonSeamFanReplayOutput)) Input_blackBigonSeamWithFans Output_blackBigonSeamWithFans := by
  let source := projectFirst Replay Frame
  let clock := prodBitEncoding Step Tape
  let addresses := prodBitEncoding groupedWordStateBits (prodBitEncoding Names Names)
  let step := (projectFirst Step Tape).comp ((projectSecond addresses clock).comp source)
  let frame := projectSecond Replay Frame
  let roots := (projectFirst Roots_blackBigonSeamWithFans (prodBitEncoding Names Dec)).comp frame
  let original := (projectSecond Roots_blackBigonSeamWithFans (prodBitEncoding Names Dec)).comp frame
  let corners := (projectFirst Names Dec).comp original
  let decoder := (projectSecond Names Dec).comp original
  let replay := blackBigonSeamReplayProgram.comp source
  let payload := (optionGetD Base_blackBigonSeamWithFans (.empty,none)).comp replay
  let opt := optionBitEncoding Receipt
  let receipt := (projectSecond blackBigonProjectedReplayOutputBits opt).comp payload
  let selected := (optionGetD Receipt ((false,0),[],0,0,0)).comp receipt
  let grouped := (projectFirst blackBigonProjectedReplayOutputBits opt).comp payload
  let rootHandles := prodBitEncoding N_blackBigonSeamWithFans N_blackBigonSeamWithFans
  let groupHead := prodBitEncoding addressedWordBits rootHandles
  let names := prodBitEncoding groupHead Names
  let paths := listBitEncoding archivedHostLeafPathBits
  let head := (projectFirst names paths).comp grouped
  let words := (projectFirst addressedWordBits rootHandles).comp ((projectFirst groupHead Names).comp head)
  let read := blackBigonSeamFanReplayProgram.comp ((step.fanout roots).fanout
    (selected.fanout ((words.fanout corners).fanout decoder)))
  let paid := (selectByBool Fans).comp (((optionIsSome Receipt).comp receipt).fanout
    (read.fanout (constant Input_blackBigonSeamWithFans Fans none)))
  let pair := (optionSome (prodBitEncoding Base_blackBigonSeamWithFans Fans)).comp (payload.fanout paid)
  exact (selectByBool Output_blackBigonSeamWithFans).comp (((optionIsSome Base_blackBigonSeamWithFans).comp replay).fanout
    (pair.fanout (constant Input_blackBigonSeamWithFans Output_blackBigonSeamWithFans none)))

attribute [local irreducible] blackBigonSeamReplayProgram blackBigonSeamFanReplayProgram

namespace BlackBigonControlPaths

variable {step : FieldedCheckerboardStep} {host : ProjectedHostTree} (controls : BlackBigonControlPaths step host)

attribute [local irreducible] blackBigonSeamWithFansProgram cornerFanStripReplayProgram decoderFanStripReplayProgram

end BlackBigonControlPaths

end SymPlGH.Record
