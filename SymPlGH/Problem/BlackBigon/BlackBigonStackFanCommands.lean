module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFold
public import SymPlGH.Problem.BlackBigon.BlackBigonStackReplay
public import SymPlGH.Complexity.Structured.FramedListZipDefault

/-!
# Build the fan command list from the actual two-cut receipt

First and second stack visits retain their original flag names.
Each visit reads its local order row at the same measured index.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackBigonStackFanCommands := natBitEncoding
abbrev BlackBigonStackFanCommands.Visit := prodBitEncoding N_blackBigonStackFanCommands N_blackBigonStackFanCommands
open BlackBigonStackFanCommands
abbrev BlackBigonStackFanCommands.Visits := listBitEncoding Visit
abbrev BlackBigonStackFanCommands.Order := listBitEncoding boolBitEncoding
abbrev BlackBigonStackFanCommands.Orders := listBitEncoding Order
abbrev BlackBigonStackFanCommands.Mark := liveHostProjectorMarkBits
abbrev BlackBigonStackFanCommands.Labels := prodBitEncoding Visits Visits
abbrev Group_blackBigonStackFanCommands := blackBigonProjectedReplayOutputBits
abbrev BlackBigonStackFanCommands.Registry := listBitEncoding N_blackBigonStackFanCommands
abbrev BlackBigonStackFanCommands.Head := prodBitEncoding fieldedCheckerboardStepBits blackBigonStackReplayOutputBits
abbrev OrderRows := prodBitEncoding Orders Orders
abbrev Input_blackBigonStackFanCommands := prodBitEncoding Head OrderRows
abbrev BlackBigonStackFanCommands.Command := blackBigonStackFanCommandBits
abbrev BlackBigonStackFanCommands.Commands := listBitEncoding Command

def labelStackCommand : Program (LiveHostProjectorMark × ((ℕ × ℕ) × List Bool))
    BlackBigonStackFanCommand (prodBitEncoding Mark (prodBitEncoding Visit Order)) Command := by
  let mark := projectFirst Mark (prodBitEncoding Visit Order)
  let row := projectSecond Mark (prodBitEncoding Visit Order)
  exact (mark.fanout ((projectFirst Visit Order).comp row)).fanout ((projectSecond Visit Order).comp row)

/-- Preserve the visit order from the grouped two-cut receipt. -/
def blackBigonStackFanCommandsProgram :
    Program ((FieldedCheckerboardStep × BlackBigonStackReplayOutput) × (List (List Bool) × List (List Bool)))
      (List BlackBigonStackFanCommand) Input_blackBigonStackFanCommands Commands := by
  let request := projectFirst Head OrderRows
  let order := projectSecond Head OrderRows
  let step := (projectFirst fieldedCheckerboardStepBits blackBigonStackReplayOutputBits).comp request
  let marks := blackBigonProjectedMarksProgram.comp step
  let result := (projectSecond fieldedCheckerboardStepBits blackBigonStackReplayOutputBits).comp request
  let visits := (projectSecond Registry Labels).comp ((projectSecond Group_blackBigonStackFanCommands (prodBitEncoding Registry Labels)).comp
      result)
  let zipped := zipFramedListsWithDefault Visit Order []
  let first := zipped.comp (((projectFirst Visits Visits).comp visits).fanout ((projectFirst Orders Orders).comp order))
  let last := zipped.comp (((projectSecond Visits Visits).comp visits).fanout
      ((projectSecond Orders Orders).comp order))
  let row := retainedWordRow labelStackCommand
  exact (appendFramedList Command).comp ((row.comp (((projectFirst Mark Mark).comp marks).fanout first)).fanout
    (row.comp (((projectSecond Mark Mark).comp marks).fanout last)))

attribute [local irreducible] blackBigonProjectedMarksProgram

end SymPlGH.Record
