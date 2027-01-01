module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanCommands

/-!
# The fan commands from the live base stack of a black leaf

The runtime's first stack enters the detached tip word. The
second stack retains its original base mark and drives the moves
on the old decoder and live corner arms of that base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

abbrev N_blackLeafBaseFanCommands := natBitEncoding
abbrev Pair_blackLeafBaseFanCommands := prodBitEncoding N_blackLeafBaseFanCommands N_blackLeafBaseFanCommands
abbrev BlackLeafBaseFanCommands.Visits := listBitEncoding Pair_blackLeafBaseFanCommands
open BlackLeafBaseFanCommands
abbrev BlackLeafBaseFanCommands.Order := listBitEncoding boolBitEncoding
abbrev BlackLeafBaseFanCommands.Orders := listBitEncoding Order
abbrev BlackLeafBaseFanCommands.Step := fieldedCheckerboardStepBits
abbrev BlackLeafBaseFanCommands.Mark := liveHostProjectorMarkBits
abbrev BlackLeafBaseFanCommands.Receipt := blackBigonStackReplayOutputBits
abbrev BlackLeafBaseFanCommands.Command := blackBigonStackFanCommandBits
abbrev BlackLeafBaseFanCommands.Commands := listBitEncoding Command
abbrev Input_blackLeafBaseFanCommands := prodBitEncoding (prodBitEncoding Step Receipt) Orders

/-- The input of the base fan command reader. -/
abbrev BlackLeafBaseFanCommandsInput := (FieldedCheckerboardStep × BlackBigonStackReplayOutput) × List (List Bool)

/-- Take the actual base suffix of the two-stack replay. Each cut
receives its own row of original corner word orders. -/
def blackLeafBaseFanCommandsProgram : Program BlackLeafBaseFanCommandsInput
    (List BlackBigonStackFanCommand) Input_blackLeafBaseFanCommands Commands := by
  let request := projectFirst (prodBitEncoding Step Receipt) Orders
  let step := (projectFirst Step Receipt).comp request
  let mark := (projectSecond Mark Mark).comp (blackBigonProjectedMarksProgram.comp step)
  let receipt := (projectSecond Step Receipt).comp request
  let registry := listBitEncoding N_blackLeafBaseFanCommands
  let visits := (projectSecond Visits Visits).comp ((projectSecond registry (prodBitEncoding Visits Visits)).comp
    ((projectSecond blackBigonProjectedReplayOutputBits (prodBitEncoding registry (prodBitEncoding Visits Visits))).comp
        receipt))
  let rows := (zipFramedListsWithDefault Pair_blackLeafBaseFanCommands Order []).comp
    (visits.fanout (projectSecond (prodBitEncoding Step Receipt) Orders))
  let row := projectSecond Mark (prodBitEncoding Pair_blackLeafBaseFanCommands Order)
  let label := ((projectFirst Mark (prodBitEncoding Pair_blackLeafBaseFanCommands Order)).fanout ((projectFirst Pair_blackLeafBaseFanCommands Order).comp row)).fanout
    ((projectSecond Pair_blackLeafBaseFanCommands Order).comp row)
  exact (retainedWordRow label).comp (mark.fanout rows)

attribute [local irreducible] blackBigonProjectedMarksProgram

end SymPlGH.Record
