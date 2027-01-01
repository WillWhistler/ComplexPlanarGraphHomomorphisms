module

public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackBounds
public import SymPlGH.Problem.BlackBigon.BlackBigonCornerStackRegistry
public import SymPlGH.Problem.Terminal.TerminalProjectedFringeCensus
public import SymPlGH.Problem.BlackBigon.BlackBigonStackReplay

/-!
# Preserve the typed word table through a black-bigon replay

The stack and sort writer extends the entering word table
using only the old address bounds. The certificate for the two new
group addresses is independent of the colours chosen at the seams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry SymPlGH.Record.ProjectedHostCornerContext

attribute [local irreducible] blackBigonStackReplayProgram blackBigonStackReplayRetainedProgram
    blackBigonStackSortedProgram
  blackBigonProjectedMarksProgram blackBigonStackTapeProgram blackBigonProjectedArcsProgram
  blackBigonStepSlotsProgram archivedHostGroupedProgram

end SymPlGH.Record
