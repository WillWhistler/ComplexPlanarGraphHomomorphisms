module

public import SymPlGH.Problem.Degree.DegreeTwoEndpointFans
public import SymPlGH.Problem.Degree.DegreeTwoProjectedHostReads
public import SymPlGH.Problem.Projected.ProjectedCornerPairOpen
public import SymPlGH.Problem.BlackBigon.BlackBigonFanPrefixBudget

/-!
# Replay the two opened endpoint stacks before fusing the roots

The following flag supplies the first fan and the incoming flag supplies
the second. Both keep their old contour names until all visits have been
written. The initial registry contains the two split pieces of every
opened strip, and each visit extends that same registry.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

abbrev N_degreeTwoOpenedFanFold := natBitEncoding
abbrev DegreeTwoOpenedFanFold.Names := listBitEncoding N_degreeTwoOpenedFanFold
open DegreeTwoOpenedFanFold
abbrev DegreeTwoOpenedFanFold.PortRow := listBitEncoding physicalRootPortBits
abbrev DegreeTwoOpenedFanFold.Step := fieldedCheckerboardStepBits
abbrev DegreeTwoOpenedFanFold.Contour := prodBitEncoding rootRosterBits N_degreeTwoOpenedFanFold
abbrev DegreeTwoOpenedFanFold.Clock := copyFanClockBits
abbrev Mark_degreeTwoOpenedFanFold := liveHostProjectorMarkBits
abbrev DegreeTwoOpenedFanFold.Visit := prodBitEncoding N_degreeTwoOpenedFanFold N_degreeTwoOpenedFanFold
abbrev DegreeTwoOpenedFanFold.Visits := listBitEncoding Visit
abbrev DegreeTwoOpenedFanFold.Command := blackBigonStackFanCommandBits
abbrev DegreeTwoOpenedFanFold.Commands := listBitEncoding Command
abbrev DegreeTwoOpenedFanFold.Opened := projectedCornerPairOpenOutputBits
abbrev OpenClock := prodBitEncoding Clock Opened
abbrev OpenInput := prodBitEncoding Step Opened
abbrev Word_degreeTwoOpenedFanFold := prodBitEncoding addressedWordBits Names
abbrev DegreeTwoOpenedFanFold.Paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
abbrev Data_degreeTwoOpenedFanFold := prodBitEncoding Word_degreeTwoOpenedFanFold Paths
abbrev State_degreeTwoOpenedFanFold := blackBigonStackFanOuterStateBits
abbrev DegreeTwoOpenedFanFold.Caps := unaryNatBitEncoding

/-- The input of the opened fan fold. -/
abbrev DegreeTwoOpenedFanFoldInput := (CopyFanClock × ProjectedCornerPairOpenOutput) ×
  ((AddressedWord × List ℕ) × (DecoderStripPaths × DecoderStripPaths))
/-- The bit encoding of `DegreeTwoOpenedFanFoldInput`, as pairs of `OpenClock` and `Data`. -/
abbrev degreeTwoOpenedFanFoldInputBits : BitEncoding DegreeTwoOpenedFanFoldInput := prodBitEncoding OpenClock Data_degreeTwoOpenedFanFold

abbrev Input_degreeTwoOpenedFanFold := degreeTwoOpenedFanFoldInputBits

/-- Use the original endpoint on the entering numbered root roster. -/
def degreeTwoCopyFanSelector : PhysicalCopyFanSelector := by
  let clock := projectFirst Clock Mark_degreeTwoOpenedFanFold
  let mark := projectSecond Clock Mark_degreeTwoOpenedFanFold
  let step := (projectFirst Step Contour).comp clock
  let roots := (projectFirst rootRosterBits N_degreeTwoOpenedFanFold).comp ((projectSecond Step Contour).comp clock)
  let name := (projectSecond boolBitEncoding N_degreeTwoOpenedFanFold).comp mark
  exact (projectSecond PortRow PortRow).comp (degreeTwoEndpointFanProgram.comp ((step.fanout roots).fanout name))

def degreeTwoFanCommandProgram : Program (LiveHostProjectorMark × (ℕ × ℕ)) BlackBigonStackFanCommand
    (prodBitEncoding Mark_degreeTwoOpenedFanFold Visit) Command :=
  (Program.identity (prodBitEncoding Mark_degreeTwoOpenedFanFold Visit)).fanout
    (constant (prodBitEncoding Mark_degreeTwoOpenedFanFold Visit) (listBitEncoding boolBitEncoding) [])

/-- The root-end insertion needs no marked exception to the default
order. Both lists preserve the order printed in the opened receipt. -/
def degreeTwoOpenedFanCommandsProgram : Program (FieldedCheckerboardStep × ProjectedCornerPairOpenOutput)
    (List BlackBigonStackFanCommand) OpenInput Commands := by
  let step := projectFirst Step Opened
  let opened := projectSecond Step Opened
  let tape := listBitEncoding projectedHostTokenBits
  let visitBanks := prodBitEncoding Visits Visits
  let visits := (projectSecond tape visitBanks).comp ((projectSecond Names (prodBitEncoding tape visitBanks)).comp
      opened)
  let following := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let incoming := originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step)
  let call := retainedWordRow degreeTwoFanCommandProgram
  exact (appendFramedList Command).comp
    ((call.comp (following.fanout ((projectFirst Visits Visits).comp visits))).fanout
      (call.comp (incoming.fanout ((projectSecond Visits Visits).comp visits))))

def degreeTwoOpenedFanStartProgram : Program DegreeTwoOpenedFanFoldInput BlackBigonStackFanOuterState Input_degreeTwoOpenedFanFold
    State_degreeTwoOpenedFanFold := by
  let clock := (projectFirst Clock Opened).comp (projectFirst OpenClock Data_degreeTwoOpenedFanFold)
  let opened := (projectSecond Clock Opened).comp (projectFirst OpenClock Data_degreeTwoOpenedFanFold)
  let registry := (projectFirst Names (prodBitEncoding (listBitEncoding projectedHostTokenBits)
      (prodBitEncoding Visits Visits))).comp opened
  let data := projectSecond OpenClock Data_degreeTwoOpenedFanFold
  let words := (projectFirst Word_degreeTwoOpenedFanFold Paths).comp data
  let paths := (projectSecond Word_degreeTwoOpenedFanFold Paths).comp data
  let carry := words.fanout (((projectFirst decoderStripPathsBits decoderStripPathsBits).comp paths).fanout registry)
  exact (clock.fanout ((optionSome blackBigonStackFanCarryBits).comp carry)).fanout
    ((projectSecond decoderStripPathsBits decoderStripPathsBits).comp paths)

/-- Measure both lists on the same entering roster and execute every
visit within the resulting unary size allowance. -/
def degreeTwoOpenedFanFoldProgram : Program DegreeTwoOpenedFanFoldInput (ℕ × BlackBigonStackFanOuterState)
    Input_degreeTwoOpenedFanFold (prodBitEncoding Caps State_degreeTwoOpenedFanFold) := by
  let before := projectFirst OpenClock Data_degreeTwoOpenedFanFold
  let clock := (projectFirst Clock Opened).comp before
  let step := (projectFirst Step Contour).comp clock
  let opened := (projectSecond Clock Opened).comp before
  let initial := degreeTwoOpenedFanStartProgram
  let visits := degreeTwoOpenedFanCommandsProgram.comp (step.fanout opened)
  let keep := originalProjectedHostMarkProgram.comp (degreeTwoStepFollowingHostProgram.comp step)
  let remove := originalProjectedHostMarkProgram.comp (degreeTwoStepAnchorProgram.comp step)
  let following := degreeTwoCopyFanSelector.comp (clock.fanout keep)
  let incoming := degreeTwoCopyFanSelector.comp (clock.fanout remove)
  let allArms := (appendFramedList physicalRootPortBits).comp (following.fanout incoming)
  let cap := blackBigonFanBudgetProgram.comp (initial.fanout (visits.fanout allArms))
  exact (copyFanOuterFoldProgram (physicalCopyFanClockReplayProgram degreeTwoCopyFanSelector)).comp
    ((cap.fanout initial).fanout visits)

attribute [local irreducible] copyFanOuterFoldProgram blackBigonFanBudgetProgram degreeTwoOpenedFanCommandsProgram
  degreeTwoCopyFanSelector degreeTwoStepFollowingHostProgram degreeTwoStepAnchorProgram

end SymPlGH.Record
