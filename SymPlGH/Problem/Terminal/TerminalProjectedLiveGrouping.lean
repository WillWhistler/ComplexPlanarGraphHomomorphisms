module

public import SymPlGH.Problem.Terminal.TerminalProjectedGrouping
public import SymPlGH.Problem.Projected.ProjectedLiveHostSelect
public import SymPlGH.Problem.Projected.ProjectedHostInverseFace

/-!
# Select the terminal projected row with the shared live-host read

The original folded base chooses its complete current host.
The same resolved row then supplies the old terminal grouping,
including the two numbered COPY contours.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_terminalProjectedLiveGrouping := natBitEncoding
abbrev B_terminalProjectedLiveGrouping := boolBitEncoding
abbrev TerminalProjectedLiveGrouping.Mark := liveHostProjectorMarkBits
open TerminalProjectedLiveGrouping
abbrev TerminalProjectedLiveGrouping.Ctx := terminalProjectedRootInputBits
abbrev Names_terminalProjectedLiveGrouping := listBitEncoding N_terminalProjectedLiveGrouping
abbrev Row_terminalProjectedLiveGrouping := listBitEncoding projectedHostLocalInstructionBits
abbrev Rows_terminalProjectedLiveGrouping := listBitEncoding Row_terminalProjectedLiveGrouping
abbrev TerminalProjectedLiveGrouping.Banks := prodBitEncoding Rows_terminalProjectedLiveGrouping Rows_terminalProjectedLiveGrouping
abbrev TerminalProjectedLiveGrouping.Tape := listBitEncoding projectedHostTokenBits
private abbrev Tapes := listBitEncoding Tape
abbrev TerminalProjectedLiveGrouping.Words := prodBitEncoding groupedWordStateBits Names_terminalProjectedLiveGrouping
abbrev MarkData := prodBitEncoding Ctx Banks
abbrev Input_terminalProjectedLiveGrouping := prodBitEncoding Words MarkData
abbrev TerminalProjectedLiveGrouping.Clock := prodBitEncoding fieldedCheckerboardStepBits N_terminalProjectedLiveGrouping
abbrev State_terminalProjectedLiveGrouping := prodBitEncoding rootRosterBits boundHostStateBits
abbrev TerminalProjectedLiveGrouping.Command := selectedHostRecipeInputBits
abbrev CtxData := prodBitEncoding liveHostSlotDirectoryBits
  (prodBitEncoding (prodBitEncoding Names_terminalProjectedLiveGrouping (listBitEncoding Names_terminalProjectedLiveGrouping)) (prodBitEncoding Names_terminalProjectedLiveGrouping Names_terminalProjectedLiveGrouping))

/-- The input of the terminal projected live grouping: the grouped word state with its row, and the
    root input with the live host rows. -/
abbrev TerminalProjectedLiveGroupingInput := (GroupedWordState × List ℕ) ×
  (TerminalProjectedRootInput × (List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)))

def terminalOriginalProjectorProgram : Program ℕ LiveHostProjectorMark N_terminalProjectedLiveGrouping Mark :=
  ((ofFiniteDomain B_terminalProjectedLiveGrouping B_terminalProjectedLiveGrouping Bool.not).comp parity).fanout (Program.identity N_terminalProjectedLiveGrouping)

private theorem terminalOriginalProjectorProgram_run (a : ℕ) :
    terminalOriginalProjectorProgram.run a = originalProjectedHostMark a := by
  simp only [terminalOriginalProjectorProgram,Program.fanout_run,Program.comp_run,ofFiniteDomain_run,parity_run,
    Program.identity_run,originalProjectedHostMark,openedLeafShore]

/-- The common live-row search supplies the terminal host from
the original base mark in the numbered step. -/
def terminalProjectedLiveGroupingProgram : Program TerminalProjectedLiveGroupingInput
    (ℕ × ((AddressedWord × (ℕ × ℕ)) × List ℕ)) Input_terminalProjectedLiveGrouping (prodBitEncoding N_terminalProjectedLiveGrouping sortedFringeGroupedStateBits) := by
  let stored := projectSecond Words MarkData
  let ctx := (projectFirst Ctx Banks).comp stored
  let input := (projectFirst Command CtxData).comp ctx
  let step := (projectFirst fieldedCheckerboardStepBits N_terminalProjectedLiveGrouping).comp ((projectFirst Clock State_terminalProjectedLiveGrouping).comp input)
  let labels := foldedWhiteStepSlotsProgram.comp step
  let base := (projectFirst N_terminalProjectedLiveGrouping (prodBitEncoding N_terminalProjectedLiveGrouping (prodBitEncoding N_terminalProjectedLiveGrouping B_terminalProjectedLiveGrouping))).comp labels
  let anchor := terminalOriginalProjectorProgram.comp base
  let bank := (projectSecond Ctx Banks).comp stored
  let owner := projectedLiveHostIndexProgram.comp (bank.fanout anchor)
  let position := projectFirst N_terminalProjectedLiveGrouping Input_terminalProjectedLiveGrouping
  let original := projectSecond N_terminalProjectedLiveGrouping Input_terminalProjectedLiveGrouping
  let tapes := projectedLiveHostTapesProgram.comp (bank.comp original)
  let selected := (selectFramedListGetD Tape []).comp (position.fanout tapes)
  let groups := terminalProjectedGroupingProgram.comp
    (((projectFirst Words MarkData).comp original).fanout ((ctx.comp original).fanout selected))
  exact (position.fanout groups).comp (owner.fanout (Program.identity Input_terminalProjectedLiveGrouping))

set_option maxRecDepth 1900 in
/-- The live grouping program finds the live host with the base mark and runs the projected
    grouping on its tape. -/
theorem terminalProjectedLiveGroupingProgram_run (words : GroupedWordState) (strips : List ℕ)
    (ctx : TerminalProjectedRootInput) (saved live : List (List ProjectedHostLocalInstruction)) :
    let base := (foldedWhiteStepSlotsProgram.run ctx.1.1.1).1
    let owner := projectedLiveHostIndexProgram.run ((saved,live),originalProjectedHostMark base)
    let tape := ((projectedLiveHostTapesProgram.run (saved,live))[owner]?).getD []
    terminalProjectedLiveGroupingProgram.run ((words,strips),ctx,saved,live) =
      (owner,terminalProjectedGroupingProgram.run ((words,strips),ctx,tape)) := by
  simp only [terminalProjectedLiveGroupingProgram,SymPlGH.Source.numericFoldedLeafSlotsBits,
    Program.comp_run,Program.fanout_run,projectFirst_run,
    projectSecond_run,terminalOriginalProjectorProgram_run,selectFramedListGetD_run,Program.identity_run]
  rfl

attribute [local irreducible] terminalProjectedLiveGroupingProgram terminalProjectedGroupingProgram
  foldedWhiteStepSlotsProgram projectedLiveHostTapesProgram projectedLiveHostIndexProgram

set_option maxRecDepth 2100 in
/-- The same selected row supplies the proof of the base's
presence, its original archive index, and the exact input to the
paid two-root grouping. -/
theorem terminalProjectedLiveGroupingProgram_selected (words : GroupedWordState) (strips : List ℕ)
    (ctx : TerminalProjectedRootInput) {saved live : List (List ProjectedHostLocalInstruction)}
        {trees : ℕ → ProjectedHostTree}
    (archive : ProjectedHostArchiveRead (saved ++ live) trees)
    (linear : (AddressedPostorder.references (saved ++ live)).Nodup) :
    let base := originalProjectedHostMark (foldedWhiteStepSlotsProgram.run ctx.1.1.1).1
    (∃ i : Fin live.length, base ∈ (projectedHostCornerOccurrences (trees (saved.length+i.val))).map Prod.fst) →
    ∃ i : Fin live.length,
      base ∈ (projectedHostCornerOccurrences (trees (saved.length+i.val))).map Prod.fst ∧
      terminalProjectedLiveGroupingProgram.run ((words,strips),ctx,saved,live) =
        (i.val,terminalProjectedGroupingProgram.run ((words,strips),ctx,(trees (saved.length+i.val)).postorder)) := by
  intro base present
  have known := projectedLiveHostIndexProgram_exact archive linear base present
  let owner := projectedLiveHostIndexProgram.run ((saved,live),base)
  change owner < live.length ∧ base ∈ (projectedHostCornerOccurrences (trees (saved.length+owner))).map
      Prod.fst at known
  refine ⟨⟨owner,known.1⟩,known.2,?_⟩
  rw [terminalProjectedLiveGroupingProgram_run,projectedLiveHostTapesProgram_read archive linear]
  change (owner,terminalProjectedGroupingProgram.run ((words,strips),ctx,
    (List.ofFn (fun i : Fin live.length => (trees (saved.length+i.val)).postorder))[owner]?.getD [])) = _
  rw [List.getElem?_ofFn,dite_eq_left known.1,Option.getD_some]

end SymPlGH.Record
