module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackReplay
public import SymPlGH.Problem.BlackLeaf.BlackLeafNumberedStackClosure
public import SymPlGH.Complexity.Structured.OptionMapWithRetained

/-!
# Run the counted black-leaf preparation and closure at one cut

The grouped receipt keeps the original pre-sort bindings. The
retiring tip uses the first printed stack and its own public shore.
The next owner can read the preserved groups and the completed tip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafStackRuntime := natBitEncoding
abbrev Names_blackLeafStackRuntime := listBitEncoding N_blackLeafStackRuntime
abbrev Pair_blackLeafStackRuntime := prodBitEncoding N_blackLeafStackRuntime N_blackLeafStackRuntime
abbrev W_blackLeafStackRuntime := addressedWordBits
abbrev Group_blackLeafStackRuntime := groupedWordStateBits
abbrev State_blackLeafStackRuntime := sortedFringeGroupedStateBits
abbrev Roots_blackLeafStackRuntime := listBitEncoding (listBitEncoding physicalRootPortBits)
abbrev BlackLeafStackRuntime.Step := fieldedCheckerboardStepBits
open BlackLeafStackRuntime
abbrev BlackLeafStackRuntime.Arc := listBitEncoding archivedHostTokenBits
abbrev BlackLeafStackRuntime.Arcs := prodBitEncoding Names_blackLeafStackRuntime Arc
abbrev BlackLeafStackRuntime.Host := prodBitEncoding Step (listBitEncoding projectedHostTokenBits)
abbrev Directories := prodBitEncoding Group_blackLeafStackRuntime (prodBitEncoding Names_blackLeafStackRuntime Names_blackLeafStackRuntime)
abbrev Input_blackLeafStackRuntime := prodBitEncoding blackBigonProjectedReplayInputBits Roots_blackLeafStackRuntime
abbrev Output_blackLeafStackRuntime := prodBitEncoding blackBigonStackRetainedOutputBits blackLeafNumberedTipBits
abbrev BlackLeafStackRuntime.Completion := prodBitEncoding blackBigonStackRetainedOutputBits Input_blackLeafStackRuntime

/-- The input of the stack runtime. -/
abbrev BlackLeafStackRuntimeInput := BlackBigonProjectedReplayInput × RootRoster
/-- The output of the stack runtime. -/
abbrev BlackLeafStackRuntimeOutput := BlackBigonStackRetainedOutput × BlackLeafNumberedTip

/-- The bit encoding of `BlackLeafStackRuntimeInput`. -/
abbrev blackLeafStackRuntimeInputBits : BitEncoding BlackLeafStackRuntimeInput := Input_blackLeafStackRuntime
/-- The bit encoding of `BlackLeafStackRuntimeOutput`. -/
abbrev blackLeafStackRuntimeOutputBits : BitEncoding BlackLeafStackRuntimeOutput := Output_blackLeafStackRuntime

def completeBlackLeafStack : Program (BlackBigonStackRetainedOutput × BlackLeafStackRuntimeInput)
    BlackLeafNumberedTip Completion blackLeafNumberedTipBits := by
  let prepared := projectFirst blackBigonStackRetainedOutputBits Input_blackLeafStackRuntime
  let source := projectSecond blackBigonStackRetainedOutputBits Input_blackLeafStackRuntime
  let replay := (projectFirst blackBigonProjectedReplayInputBits Roots_blackLeafStackRuntime).comp source
  let contours := (projectSecond blackBigonProjectedReplayInputBits Roots_blackLeafStackRuntime).comp source
  let host := (projectSecond Directories Host).comp replay
  let step := (projectFirst Step (listBitEncoding projectedHostTokenBits)).comp host
  let dirs := (projectFirst Directories Host).comp replay
  let old := (projectFirst Group_blackLeafStackRuntime (prodBitEncoding Names_blackLeafStackRuntime Names_blackLeafStackRuntime)).comp dirs
  let empty := (projectSecond W_blackLeafStackRuntime N_blackLeafStackRuntime).comp old
  let lookup := (projectSecond Group_blackLeafStackRuntime (prodBitEncoding Names_blackLeafStackRuntime Names_blackLeafStackRuntime)).comp dirs
  let roots := (projectFirst Names_blackLeafStackRuntime Names_blackLeafStackRuntime).comp lookup
  let registry := (projectSecond Names_blackLeafStackRuntime Names_blackLeafStackRuntime).comp lookup
  let CutVisits := listBitEncoding Pair_blackLeafStackRuntime
  let StackRegisters := prodBitEncoding Names_blackLeafStackRuntime (prodBitEncoding CutVisits CutVisits)
  let receipt := (projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp prepared
  let group := (projectFirst blackBigonProjectedReplayOutputBits StackRegisters).comp receipt
  let emitted := (projectFirst State_blackLeafStackRuntime (listBitEncoding archivedHostLeafPathBits)).comp group
  let raw := (projectFirst (prodBitEncoding W_blackLeafStackRuntime Pair_blackLeafStackRuntime) Names_blackLeafStackRuntime).comp emitted
  let words := (projectFirst W_blackLeafStackRuntime Pair_blackLeafStackRuntime).comp raw
  let groups := (projectSecond W_blackLeafStackRuntime Pair_blackLeafStackRuntime).comp raw
  let selected := blackLeafTipHostGroupProgram.comp (step.fanout groups)
  let moves := (projectSecond blackBigonProjectedReplayOutputBits StackRegisters).comp receipt
  let visits := (projectFirst CutVisits CutVisits).comp ((projectSecond Names_blackLeafStackRuntime
      (prodBitEncoding CutVisits CutVisits)).comp moves)
  let tip := blackLeafOldTipWordProgram.comp (((words.fanout empty).fanout roots).fanout (step.fanout contours))
  let marks := blackBigonProjectedMarksProgram.comp step
  let first := (projectFirst liveHostProjectorMarkBits liveHostProjectorMarkBits).comp marks
  let side := (projectFirst boolBitEncoding N_blackLeafStackRuntime).comp first
  let bent := blackLeafTipStackWordProgram.comp (tip.fanout (registry.fanout (side.fanout visits)))
  let arc := (projectSecond blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp prepared
  let front := (projectFirst Arc Names_blackLeafStackRuntime).comp arc
  let beforeSort := (projectSecond Arc Names_blackLeafStackRuntime).comp arc
  let right := (optionSome Arcs).comp (beforeSort.fanout front)
  let sweep := (selectByBool (optionBitEncoding Arcs)).comp
    (side.fanout (right.fanout (constant Completion (optionBitEncoding Arcs) none)))
  exact blackLeafTipFinishProgram.comp (bent.fanout ((empty.fanout selected).fanout sweep))

/-- The sorted output of the stack runtime. -/
abbrev BlackLeafStackSortedRuntimeOutput := BlackBigonStackSortedOutput × BlackLeafNumberedTip

/-- The bit encoding of `BlackLeafStackSortedRuntimeOutput`, as pairs of
    `blackBigonStackSortedOutputBits` and `blackLeafNumberedTipBits`. -/
abbrev blackLeafStackSortedRuntimeOutputBits : BitEncoding BlackLeafStackSortedRuntimeOutput :=
  prodBitEncoding blackBigonStackSortedOutputBits blackLeafNumberedTipBits

abbrev BlackLeafStackRuntime.Sorted := blackBigonStackSortedOutputBits

def defaultSortedStack : BlackBigonStackSortedOutput :=
  (((.empty,[],[],[]),([],[])),(([],[]),[]))

/-- Use the same placed grouping receipt to complete the physical
tip and retain the ordered original fringe names. -/
def blackLeafStackSortedRuntimeProgram :
    Program BlackLeafStackRuntimeInput (Option BlackLeafStackSortedRuntimeOutput) Input_blackLeafStackRuntime
      (optionBitEncoding blackLeafStackSortedRuntimeOutputBits) := by
  let before := (blackBigonStackSortedProgram.comp (projectFirst blackBigonProjectedReplayInputBits Roots_blackLeafStackRuntime))
  let result := completeBlackLeafStack.comp
    (((projectFirst blackBigonStackRetainedOutputBits fringeSortStateBits).comp (projectFirst Sorted Input_blackLeafStackRuntime)).fanout
      (projectSecond Sorted Input_blackLeafStackRuntime))
  exact (mapOptionWithRetained result defaultSortedStack).comp (before.fanout (Program.identity Input_blackLeafStackRuntime))

/-- Keep the paid group and the exact tip in the original format. -/
def blackLeafStackRuntimeProgram :
    Program BlackLeafStackRuntimeInput (Option BlackLeafStackRuntimeOutput) Input_blackLeafStackRuntime (optionBitEncoding Output_blackLeafStackRuntime) :=
  let original := ((projectFirst blackBigonStackRetainedOutputBits fringeSortStateBits).comp
    (projectFirst Sorted blackLeafNumberedTipBits)).fanout (projectSecond Sorted blackLeafNumberedTipBits)
  (mapOptionProgram original (defaultSortedStack,(0,[],0))).comp blackLeafStackSortedRuntimeProgram

attribute [local irreducible] blackBigonStackReplayRetainedProgram blackLeafOldTipWordProgram
    blackLeafTipStackWordProgram
  blackLeafTipHostGroupProgram blackLeafTipFinishProgram blackBigonProjectedMarksProgram

end SymPlGH.Record
