module

public import SymPlGH.Problem.Terminal.TerminalCopiedRootLayouts
public import SymPlGH.Problem.PhysicalCopiedRootLayout
public import SymPlGH.Problem.Projected.ProjectedHostRootSubstitution

/-!
# Read both terminal root contours at their original projected labels

The numbered folded cut still finds the two original decorated
root contours in the root roster. The projected live host supplies
their locations inside its paid product, including inside a saved
strip. No host lookup by a literal outer corner is needed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot SymPlGH.Record.SavedHostTree

abbrev N_terminalProjectedRootTapes := natBitEncoding
abbrev TerminalProjectedRootTapes.Names := listBitEncoding N_terminalProjectedRootTapes
open TerminalProjectedRootTapes
abbrev TerminalProjectedRootTapes.Mark := liveHostProjectorMarkBits
abbrev TerminalProjectedRootTapes.Command := selectedHostRecipeInputBits
abbrev TerminalProjectedRootTapes.Step := fieldedCheckerboardStepBits
abbrev TerminalProjectedRootTapes.Clock := prodBitEncoding Step N_terminalProjectedRootTapes
abbrev State_terminalProjectedRootTapes := prodBitEncoding rootRosterBits boundHostStateBits
abbrev TerminalProjectedRootTapes.Layout := liveHostSlotDirectoryBits
abbrev StripRows := prodBitEncoding Names (listBitEncoding Names)
abbrev TerminalProjectedRootTapes.Outer := prodBitEncoding Names Names
abbrev Data_terminalProjectedRootTapes := prodBitEncoding Layout (prodBitEncoding StripRows Outer)
abbrev TerminalProjectedRootTapes.Tape := listBitEncoding archivedHostTokenBits
abbrev Rows_terminalProjectedRootTapes := listBitEncoding Tape

/-- The input of the terminal projected root read: the selected host recipe, the live slot
    directory, and the root rows. -/
abbrev TerminalProjectedRootInput :=
  SelectedHostRecipeInput × (LiveHostSlotDirectory × ((List ℕ × List (List ℕ)) × (List ℕ × List ℕ)))

/-- The bit encoding of `TerminalProjectedRootInput`, as pairs of `Command` and `Data`. -/
abbrev terminalProjectedRootInputBits : BitEncoding TerminalProjectedRootInput := prodBitEncoding Command Data_terminalProjectedRootTapes

abbrev TerminalProjectedRootTapes.Ctx := terminalProjectedRootInputBits
abbrev Input_terminalProjectedRootTapes := prodBitEncoding Ctx Mark

/-- At a projected mark, print the charged COPY contour supplied
by the numbered root layout. Its original fringe handles and
all per-leg and outer strip addresses remain available. -/
def terminalProjectedRootTapeProgram : Program (TerminalProjectedRootInput × LiveHostProjectorMark)
    (List ArchivedHostToken) Input_terminalProjectedRootTapes Tape := by
  let before := projectFirst Ctx Mark
  let command := (projectFirst Command Data_terminalProjectedRootTapes).comp before
  let clock := (projectFirst Clock State_terminalProjectedRootTapes).comp command
  let negative := (projectSecond Step N_terminalProjectedRootTapes).comp clock
  let flag := (projectSecond boolBitEncoding N_terminalProjectedRootTapes).comp (projectSecond Ctx Mark)
  let socket := checkerboardBlackSocketPairProgram.comp (negative.fanout flag)
  let slot := (sumInl checkerboardSocketPairBits (sumBitEncoding N_terminalProjectedRootTapes N_terminalProjectedRootTapes)).comp socket
  let layouts := terminalCopiedRootLayoutsProgram.comp before
  let localTape := liveHostSlotInstructionsProgram.comp (layouts.fanout slot)
  exact archivedHostExpandLocalRowProgram.comp ((constant Input_terminalProjectedRootTapes Rows_terminalProjectedRootTapes []).fanout localTape)

/-- The projected root tape program expands the live slot instructions of the copied root layouts
    at the corner of the mark's black socket pair. -/
theorem terminalProjectedRootTapeProgram_run (input : TerminalProjectedRootInput) (mark : LiveHostProjectorMark) :
    terminalProjectedRootTapeProgram.run (input,mark) =
      archivedHostExpandLocalRowProgram.run ([],liveHostSlotInstructionsProgram.run
        (terminalCopiedRootLayoutsProgram.run input,corner (checkerboardBlackSocketPair input.1.1.2 mark.2))) := by
  simp only [terminalProjectedRootTapeProgram,Program.comp_run,Program.fanout_run,projectFirst_run,projectSecond_run,
    checkerboardBlackSocketPairProgram_run,sumInl_run,constant_run]

/-- A computed root layout at the original socket reads the
entire placed typed tape, with its local decoder words. -/
theorem terminalProjectedRootTapeProgram_placed (input : TerminalProjectedRootInput) (mark : LiveHostProjectorMark)
    (root : List DecoratedRootSlot) (owner : ℕ → SavedHostTree)
    (p : SavedHostSlotPlacement input.1.2.2.1 root
      (corner (checkerboardBlackSocketPair input.1.1.2 mark.2),none))
    (found : let layouts := terminalCopiedRootLayoutsProgram.run input
      layouts.2[layouts.1.idxOf (corner (checkerboardBlackSocketPair input.1.1.2 mark.2))]? = some p.localSlotCode) :
    terminalProjectedRootTapeProgram.run (input,mark) = (p.openWithOwners owner).postorder := by
  rw [terminalProjectedRootTapeProgram_run,liveHostSlotInstructionsProgram_reads p _ found,
    archivedHostExpandLocalRowProgram_run,← p.openWithOwners_postorder owner]
  apply List.flatMap_congr
  intro token used
  rcases token with literal | number
  · rfl
  · have refs := p.localInstructions_references rfl
    change archivedHostRowReferences p.localInstructions = [] at refs
    have visible : number ∈ archivedHostRowReferences p.localInstructions := List.mem_filterMap.mpr ⟨.inr number, used,
        rfl⟩
    exact (List.not_mem_nil (refs ▸ visible)).elim

end SymPlGH.Record
