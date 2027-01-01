module

public import SymPlGH.Problem.Checkerboard.CheckerboardReplayState
public import SymPlGH.Problem.Terminal.TerminalProjectedLiveGrouping

/-!
# The literal based host of a closed folded-white row

The two original controls read their current root and outer paths.
The based projected host reader selects the live row once. The
terminal receipt keeps that row's substituted physical postorder
and the addresses from its paid grouping.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "State" => CheckerboardReplayState G k
local notation "StateBits" => checkerboardReplayStateBits G k
local notation "Payments" => listBitEncoding (checkerboardReplayPaymentBits G k)
local notation "Movable" => prodBitEncoding checkerboardReplayWordsBits Payments

abbrev N_checkerboardReplayTerminalRead := natBitEncoding
abbrev B_checkerboardReplayTerminalRead := boolBitEncoding
abbrev Names_checkerboardReplayTerminalRead := listBitEncoding N_checkerboardReplayTerminalRead
abbrev Pair_checkerboardReplayTerminalRead := prodBitEncoding N_checkerboardReplayTerminalRead N_checkerboardReplayTerminalRead
abbrev CheckerboardReplayTerminalRead.Step := fieldedCheckerboardStepBits
open CheckerboardReplayTerminalRead
private abbrev Slots := numericFoldedLeafSlotsBits
abbrev CheckerboardReplayTerminalRead.RootState := prodBitEncoding rootRosterBits boundHostStateBits
abbrev CheckerboardReplayTerminalRead.Raw := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev Rows_checkerboardReplayTerminalRead := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev CheckerboardReplayTerminalRead.Layout := liveHostSlotDirectoryBits
abbrev CheckerboardReplayTerminalRead.Hosts := checkerboardReplayHostsBits
abbrev CheckerboardReplayTerminalRead.Words := checkerboardReplayWordsBits
abbrev CheckerboardReplayTerminalRead.Paths := decoderStripPathsBits
abbrev CheckerboardReplayTerminalRead.Carry := blackBigonStackFanCarryBits
abbrev CheckerboardReplayTerminalRead.CarryHead := prodBitEncoding addressedWordBits Names_checkerboardReplayTerminalRead
abbrev CheckerboardReplayTerminalRead.CarryTail := prodBitEncoding Paths Names_checkerboardReplayTerminalRead
abbrev CheckerboardReplayTerminalRead.Archives := checkerboardReplayArchivesBits
abbrev CheckerboardReplayTerminalRead.Ctx := terminalProjectedRootInputBits
abbrev CheckerboardReplayTerminalRead.Banks := prodBitEncoding Rows_checkerboardReplayTerminalRead Rows_checkerboardReplayTerminalRead
abbrev CheckerboardReplayTerminalRead.WordState := prodBitEncoding groupedWordStateBits Names_checkerboardReplayTerminalRead
abbrev Input_checkerboardReplayTerminalRead := prodBitEncoding WordState (prodBitEncoding Ctx Banks)
abbrev CheckerboardReplayTerminalRead.Result := prodBitEncoding N_checkerboardReplayTerminalRead sortedFringeGroupedStateBits
abbrev CheckerboardReplayTerminalRead.Projected := listBitEncoding projectedHostTokenBits
private abbrev terminalReadTape := listBitEncoding archivedHostTokenBits
abbrev Output_checkerboardReplayTerminalRead := prodBitEncoding addressedWordBits checkerboardReplayTerminalReceiptBits
abbrev CheckerboardReplayTerminalRead.Clock (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :=
  prodBitEncoding (checkerboardReplayStateBits G k) Step

/-- Read the terminal flag already printed in the folded-white slot row. -/
def foldedWhiteTerminalBitProgram : Program FieldedCheckerboardStep Bool Step B_checkerboardReplayTerminalRead :=
  let labels := foldedWhiteStepSlotsProgram
  let rest := (projectSecond N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead))).comp labels
  (projectSecond N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead).comp ((projectSecond N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead)).comp rest)

/-- The terminal bit program reads the white terminal bit of a folded step. -/
@[simp] theorem foldedWhiteTerminalBitProgram_run (step : FieldedCheckerboardStep) :
    foldedWhiteTerminalBitProgram.run step = (foldedWhiteStepSlotsProgram.run step).2.2.2 := rfl

namespace CheckerboardReplayState

/-- The measured outer paths are read at the two original flags,
even when the current host stores a whole saved passage there. -/
def terminalInput (state : State) (step : FieldedCheckerboardStep) : TerminalProjectedLiveGroupingInput :=
  let labels := foldedWhiteStepSlotsProgram.run step
  let paths := (state.outer.read labels.1,state.outer.read labels.2.1)
  let context : TerminalProjectedRootInput :=
    (((step,state.negativeOffset),state.roots,state.boundHosts),state.layouts,state.paths.1,paths)
  ((state.words,state.registry),context,state.projectedArchive,state.liveProjected)

end CheckerboardReplayState

set_option maxRecDepth 2500 in
def terminalInputProgram : Program (State × FieldedCheckerboardStep) TerminalProjectedLiveGroupingInput
    (Clock G k) Input_checkerboardReplayTerminalRead := by
  let state := projectFirst StateBits Step
  let step := projectSecond StateBits Step
  let fixed := (projectFirst Pair_checkerboardReplayTerminalRead (prodBitEncoding Hosts Movable)).comp state
  let values := (projectSecond Pair_checkerboardReplayTerminalRead (prodBitEncoding Hosts Movable)).comp state
  let negative := (projectFirst N_checkerboardReplayTerminalRead N_checkerboardReplayTerminalRead).comp fixed
  let empty := (projectSecond N_checkerboardReplayTerminalRead N_checkerboardReplayTerminalRead).comp fixed
  let hosts := (projectFirst Hosts Movable).comp values
  let rootState := (projectFirst RootState (prodBitEncoding Archives Layout)).comp hosts
  let archived := (projectSecond RootState (prodBitEncoding Archives Layout)).comp hosts
  let projected := (projectSecond Raw Banks).comp ((projectFirst Archives Layout).comp archived)
  let layouts := (projectSecond Archives Layout).comp archived
  let words := (projectFirst Words Payments).comp ((projectSecond Hosts Movable).comp values)
  let carry := (projectFirst Carry Paths).comp words
  let handles := (projectFirst addressedWordBits Names_checkerboardReplayTerminalRead).comp ((projectFirst CarryHead CarryTail).comp carry)
  let registry := (projectSecond Paths Names_checkerboardReplayTerminalRead).comp ((projectSecond CarryHead CarryTail).comp carry)
  let inner := (projectFirst Paths Names_checkerboardReplayTerminalRead).comp ((projectSecond CarryHead CarryTail).comp carry)
  let outer := (projectSecond Carry Paths).comp words
  let labels := foldedWhiteStepSlotsProgram.comp step
  let base := (projectFirst N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead))).comp labels
  let tip := (projectFirst N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead)).comp
    ((projectSecond N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead (prodBitEncoding N_checkerboardReplayTerminalRead B_checkerboardReplayTerminalRead))).comp labels)
  let read := firstValueForKey N_checkerboardReplayTerminalRead Names_checkerboardReplayTerminalRead []
  let paths := (read.comp (base.fanout outer)).fanout (read.comp (tip.fanout outer))
  let context := ((step.fanout negative).fanout rootState).fanout (layouts.fanout (inner.fanout paths))
  exact (((handles.fanout empty).fanout registry)).fanout (context.fanout projected)

attribute [local irreducible] foldedWhiteStepSlotsProgram terminalProjectedLiveGroupingProgram
  projectedLiveHostTapesProgram terminalProjectedRootTapeProgram projectedHostSubstituteRootsProgram

set_option maxRecDepth 2500 in
private theorem terminalInputProgram_run (state : State) (step : FieldedCheckerboardStep) :
    (terminalInputProgram (G := G) (k := k)).run (state,step) = state.terminalInput step := by
  simp only [terminalInputProgram, CheckerboardReplayState.terminalInput, numericFoldedLeafSlotsBits, Program.comp_run,
      Program.fanout_run,
    projectFirst_run,projectSecond_run,DecoderStripPaths.read]
  rfl

set_option maxRecDepth 2500 in
def retainTerminalPostorder :
    Program ((ℕ × ((AddressedWord × (ℕ × ℕ)) × List ℕ)) × TerminalProjectedLiveGroupingInput)
      (AddressedWord × CheckerboardReplayTerminalReceipt) (prodBitEncoding Result Input_checkerboardReplayTerminalRead) Output_checkerboardReplayTerminalRead := by
  let output := projectFirst Result Input_checkerboardReplayTerminalRead
  let input := projectSecond Result Input_checkerboardReplayTerminalRead
  let owner := (projectFirst N_checkerboardReplayTerminalRead sortedFringeGroupedStateBits).comp output
  let grouped := (projectSecond N_checkerboardReplayTerminalRead sortedFringeGroupedStateBits).comp output
  let signed := (projectFirst (prodBitEncoding addressedWordBits Pair_checkerboardReplayTerminalRead) Names_checkerboardReplayTerminalRead).comp grouped
  let words := (projectFirst addressedWordBits Pair_checkerboardReplayTerminalRead).comp signed
  let groups := (projectSecond addressedWordBits Pair_checkerboardReplayTerminalRead).comp signed
  let bindings := (projectSecond (prodBitEncoding addressedWordBits Pair_checkerboardReplayTerminalRead) Names_checkerboardReplayTerminalRead).comp grouped
  let data := (projectSecond WordState (prodBitEncoding Ctx Banks)).comp input
  let rows := projectedLiveHostTapesProgram.comp ((projectSecond Ctx Banks).comp data)
  let selected := (selectFramedListGetD Projected []).comp (owner.fanout rows)
  let mounted := (projectFirst Ctx Banks).comp data
  let tape := (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).comp (mounted.fanout selected)
  exact words.fanout (owner.fanout (groups.fanout (bindings.fanout tape)))

set_option maxRecDepth 2500 in
private theorem retainTerminalPostorder_run
    (output : ℕ × ((AddressedWord × (ℕ × ℕ)) × List ℕ)) (input : TerminalProjectedLiveGroupingInput) :
    let tree := ((projectedLiveHostTapesProgram.run input.2.2)[output.1]?).getD []
    let tape := (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).run (input.2.1,tree)
    retainTerminalPostorder.run (output,input) = (output.2.1.1,output.1,output.2.1.2,output.2.2,tape) := by
  simp only [retainTerminalPostorder,Program.comp_run,Program.fanout_run,
    projectFirst_run,projectSecond_run,selectFramedListGetD_run]

/-- Keep the terminal grouping and its physical host on the same
selected row and on the old shared word table. -/
def checkerboardReplayClosedFoldReadProgram :
    Program (State × FieldedCheckerboardStep) (AddressedWord × CheckerboardReplayTerminalReceipt) (Clock G k) Output_checkerboardReplayTerminalRead :=
  (retainTerminalPostorder.comp (terminalProjectedLiveGroupingProgram.fanout (Program.identity Input_checkerboardReplayTerminalRead))).comp
      terminalInputProgram

set_option maxRecDepth 2500 in
/-- Reading a closed fold groups the state's terminal input by projected live host and returns
    parts of that grouping with the host index and the root-substituted tape of the grouped host. -/
theorem checkerboardReplayClosedFoldReadProgram_run (state : State) (step : FieldedCheckerboardStep) :
    let input := state.terminalInput step
    let grouped := terminalProjectedLiveGroupingProgram.run input
    let tree := ((projectedLiveHostTapesProgram.run input.2.2)[grouped.1]?).getD []
    let tape := (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).run (input.2.1,tree)
    checkerboardReplayClosedFoldReadProgram.run (state,step) =
      (grouped.2.1.1,grouped.1,grouped.2.1.2,grouped.2.2,tape) := by
  simp only [checkerboardReplayClosedFoldReadProgram,Program.comp_run,Program.fanout_run,Program.identity_run,
    terminalInputProgram_run,retainTerminalPostorder_run]

set_option maxRecDepth 2650 in
/-- The retained postorder is the original based live row after
substituting its literal COPY contours. Its grouped addresses
come from the same selected row. -/
theorem checkerboardReplayClosedFoldReadProgram_selected
    (state : State) (step : FieldedCheckerboardStep) (trees : ℕ → ProjectedHostTree)
    (archive : ProjectedHostArchiveRead (state.projectedArchive ++ state.liveProjected) trees)
    (linear : (AddressedPostorder.references (state.projectedArchive ++ state.liveProjected)).Nodup) :
    let base := originalProjectedHostMark (foldedWhiteStepSlotsProgram.run step).1
    (∃ i : Fin state.liveProjected.length, base ∈
      (projectedHostCornerOccurrences (trees (state.projectedArchive.length+i.val))).map Prod.fst) →
    ∃ i : Fin state.liveProjected.length,
      let input := (state.terminalInput step).2.1
      let tree := trees (state.projectedArchive.length+i.val)
      let grouped := terminalProjectedGroupingProgram.run ((state.words,state.registry),input,tree.postorder)
      let tape := (projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).run (input,tree.postorder)
      base ∈ (projectedHostCornerOccurrences tree).map Prod.fst ∧
      checkerboardReplayClosedFoldReadProgram.run (state,step) =
        (grouped.1.1,i.val,grouped.1.2,grouped.2,tape) := by
  intro base marked
  let ctx := (state.terminalInput step).2.1
  obtain ⟨i,found,chosen⟩ := terminalProjectedLiveGroupingProgram_selected state.words state.registry ctx
    archive linear marked
  have literal : terminalProjectedLiveGroupingProgram.run (state.terminalInput step) =
      (i.val,terminalProjectedGroupingProgram.run ((state.words,state.registry),ctx,
        (trees (state.projectedArchive.length+i.val)).postorder)) := chosen
  have read := projectedLiveHostTapesProgram_read archive linear
  refine ⟨i,found,?_⟩
  rw [checkerboardReplayClosedFoldReadProgram_run,literal]
  change (_,_,_,_,(projectedHostSubstituteRootsProgram Ctx terminalProjectedRootTapeProgram).run
    (ctx,((projectedLiveHostTapesProgram.run (state.projectedArchive,state.liveProjected))[i.val]?).getD [])) = _
  rw [read,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

end SymPlGH.Record
