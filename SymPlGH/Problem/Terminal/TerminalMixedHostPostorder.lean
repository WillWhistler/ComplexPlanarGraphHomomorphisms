module

public import SymPlGH.Problem.Terminal.TerminalMixedHostComponents
public import SymPlGH.Problem.White.WhiteBigonMeasuredSlotTree
public import SymPlGH.Problem.BoundHostArchiveCensus
public import SymPlGH.Problem.ArchivedHostPhysicalTrees

/-!
# Read the full physical tree at the final white petal

The base and tip COPY contours occupy their own original places
in the host row. Saved passages keep their owner addresses, and
the contour is read in order from the protected base.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

private abbrev N := natBitEncoding
private abbrev B := boolBitEncoding
private abbrev Step := fieldedCheckerboardStepBits
private abbrev Clock := prodBitEncoding Step N
private abbrev Roots := rootRosterBits
private abbrev Root := listBitEncoding physicalRootPortBits
private abbrev Slot := boundHostSlotBits
private abbrev Word := boundHostWordBits
private abbrev Local := listBitEncoding archivedHostLocalInstructionBits
private abbrev Rows := listBitEncoding Local
private abbrev Tape := listBitEncoding archivedHostTokenBits
private abbrev Layouts := liveHostSlotDirectoryBits
private abbrev Readings := prodBitEncoding Rows Layouts
private abbrev Command := selectedHostRecipeInputBits
private abbrev Input := prodBitEncoding Readings Command

/-- The root contours and host slots read from a selected host recipe input. -/
abbrev terminalWhiteRawComponents (input : SelectedHostRecipeInput) := terminalWhiteBoundHostComponentsProgram.run input

end SymPlGH.Record
