module

public import SymPlGH.Problem.Degree.DegreeTwoOpenedFanFold

/-!
# Read every prefix of the measured two-endpoint fold

All physical names already occur in the entering roster. The unary
allowance accounts for the repeated path rows, and each prefix keeps
the strip addresses needed by the remaining commands.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold SymPlGH.TwoSorted

private abbrev N := natBitEncoding
private abbrev State := blackBigonStackFanOuterStateBits

attribute [local irreducible] copyFanOuterStepProgram physicalCopyFanClockReplayProgram
  degreeTwoOpenedFanFoldProgram degreeTwoEndpointFanProgram degreeTwoCopyFanSelector

end SymPlGH.Record
