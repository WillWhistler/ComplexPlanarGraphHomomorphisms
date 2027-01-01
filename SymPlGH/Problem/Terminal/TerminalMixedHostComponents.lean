module

public import SymPlGH.Problem.Terminal.TerminalWhiteHostComponents
public import SymPlGH.Problem.BoundHostStateRead
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# Read the two roots and the mixed host of the terminal petal

The last numbered row selects both original root contours
and the exact bound host. Every saved passage keeps its own
allocation index in that host.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

abbrev N_terminalMixedHostComponents := natBitEncoding
abbrev B_terminalMixedHostComponents := boolBitEncoding
abbrev TerminalMixedHostComponents.Step := fieldedCheckerboardStepBits
open TerminalMixedHostComponents
abbrev TerminalMixedHostComponents.Clock := prodBitEncoding Step N_terminalMixedHostComponents
abbrev TerminalMixedHostComponents.Root := listBitEncoding physicalRootPortBits
abbrev TerminalMixedHostComponents.Roots := rootRosterBits
abbrev TerminalMixedHostComponents.Store := hostOccurrenceStorageBits
abbrev TerminalMixedHostComponents.Hosts := boundHostRosterBits
abbrev Input_terminalMixedHostComponents := prodBitEncoding Clock (prodBitEncoding Roots boundHostStateBits)
abbrev Output_terminalMixedHostComponents := prodBitEncoding (prodBitEncoding Root Root) boundHostWordBits

/-- The program that reads the two root contours and the mixed host slots of the terminal petal. -/
def terminalWhiteBoundHostComponentsProgram :
    Program ((FieldedCheckerboardStep × ℕ) × (RootRoster × BoundHostState))
      ((List DecoratedRootSlot × List DecoratedRootSlot) × List BoundHostSlot) Input_terminalMixedHostComponents Output_terminalMixedHostComponents := by
  let clock := projectFirst Clock (prodBitEncoding Roots boundHostStateBits)
  let state := projectSecond Clock (prodBitEncoding Roots boundHostStateBits)
  let oldRoots := (projectFirst Roots boundHostStateBits).comp state
  let hosts := (projectSecond Store Hosts).comp ((projectSecond Roots boundHostStateBits).comp state)
  let slots := foldedWhiteStepSlotsProgram.comp ((projectFirst Step N_terminalMixedHostComponents).comp clock)
  let base := (projectFirst N_terminalMixedHostComponents (prodBitEncoding N_terminalMixedHostComponents (prodBitEncoding N_terminalMixedHostComponents B_terminalMixedHostComponents))).comp slots
  let tip := (projectFirst N_terminalMixedHostComponents (prodBitEncoding N_terminalMixedHostComponents B_terminalMixedHostComponents)).comp
    ((projectSecond N_terminalMixedHostComponents (prodBitEncoding N_terminalMixedHostComponents (prodBitEncoding N_terminalMixedHostComponents B_terminalMixedHostComponents))).comp slots)
  let rootAt (address : Program _ ℕ Input_terminalMixedHostComponents N_terminalMixedHostComponents) :=
    (rootWordContainingPortProgram physicalRootPortBits).comp
      (((constant Input_terminalMixedHostComponents B_terminalMixedHostComponents false).fanout address).fanout oldRoots)
  let black := checkerboardBlackSocketPairProgram.comp (((projectSecond Step N_terminalMixedHostComponents).comp clock).fanout base)
  let anchor := (sumInl checkerboardSocketPairBits (sumBitEncoding N_terminalMixedHostComponents N_terminalMixedHostComponents)).comp black
  let host := (rootWordContainingPortProgram boundHostSlotBits).comp (anchor.fanout hosts)
  exact ((rootAt base).fanout (rootAt tip)).fanout host

attribute [local irreducible] foldedWhiteStepSlotsProgram

/-- The bound host components program finds the root words containing the two step slots and the
    bound host word containing the base corner. -/
theorem terminalWhiteBoundHostComponentsProgram_run (step : FieldedCheckerboardStep) (negative : ℕ)
    (roots : RootRoster) (state : BoundHostState) :
    let slots := foldedWhiteStepSlotsProgram.run step
    let rootAt (name : ℕ) := (rootWordContainingPortProgram physicalRootPortBits).run ((false,name),roots)
    terminalWhiteBoundHostComponentsProgram.run ((step,negative),roots,state) =
      ((rootAt slots.1,rootAt slots.2.1),
        (rootWordContainingPortProgram boundHostSlotBits).run
          (corner (checkerboardBlackSocketPair negative slots.1),state.2)) := by
  simp only [terminalWhiteBoundHostComponentsProgram,Program.comp_run,Program.fanout_run,constant_run,
    projectFirst_run,projectSecond_run,checkerboardBlackSocketPairProgram_run,sumInl_run]
  rfl

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

private abbrev Even := FieldedEvenEdgefulInput R
private abbrev source (x : Even R) := publicBlockFaceMap x.val.val.graph
private abbrev trace (x : Even R) := (fieldedEvenCheckerboardTraceProgram R).run x

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram

end SymPlGH.Record
