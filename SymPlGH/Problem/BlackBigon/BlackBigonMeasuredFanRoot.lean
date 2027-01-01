module

public import SymPlGH.Problem.BlackBigon.BlackBigonFanBudgetProgram
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanFoldRoot
public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanOnGrouped

/-!
# Measure both live fans of a numbered black bigon

The receipt supplies the visits and paid group handles. The
original clock supplies both physical contours. Each visit inserts
its mate at the root end and reads one shared bounded fold.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured
open SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackBigonMeasuredFanRoot := natBitEncoding
abbrev Names_blackBigonMeasuredFanRoot := listBitEncoding N_blackBigonMeasuredFanRoot
abbrev Pair_blackBigonMeasuredFanRoot := prodBitEncoding N_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot
abbrev BlackBigonMeasuredFanRoot.Step := fieldedCheckerboardStepBits
open BlackBigonMeasuredFanRoot
abbrev Roots_blackBigonMeasuredFanRoot := rootRosterBits
abbrev BlackBigonMeasuredFanRoot.Clock := prodBitEncoding Step (prodBitEncoding Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot)
abbrev BlackBigonMeasuredFanRoot.Receipt := blackBigonStackReplayOutputBits
abbrev BlackBigonMeasuredFanRoot.Mark := liveHostProjectorMarkBits
abbrev BlackBigonMeasuredFanRoot.Visits := listBitEncoding Pair_blackBigonMeasuredFanRoot
abbrev BlackBigonMeasuredFanRoot.Order := listBitEncoding boolBitEncoding
abbrev BlackBigonMeasuredFanRoot.Orders := listBitEncoding Order
abbrev Path_blackBigonMeasuredFanRoot := decoderStripPathsBits
abbrev BlackBigonMeasuredFanRoot.Paths := prodBitEncoding Path_blackBigonMeasuredFanRoot Path_blackBigonMeasuredFanRoot
abbrev BlackBigonMeasuredFanRoot.Corners := prodBitEncoding Names_blackBigonMeasuredFanRoot Paths
abbrev BlackBigonMeasuredFanRoot.Given := prodBitEncoding Clock (prodBitEncoding Receipt Corners)
abbrev State_blackBigonMeasuredFanRoot := boundHostStateBits
abbrev Rows_blackBigonMeasuredFanRoot := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev BlackBigonMeasuredFanRoot.Before := prodBitEncoding State_blackBigonMeasuredFanRoot (prodBitEncoding (prodBitEncoding Rows_blackBigonMeasuredFanRoot Rows_blackBigonMeasuredFanRoot) liveHostSlotDirectoryBits)
abbrev BlackBigonMeasuredFanRoot.Outer := blackBigonStackFanOuterStateBits
abbrev BlackBigonMeasuredFanRoot.Commands := listBitEncoding blackBigonStackFanCommandBits
abbrev BlackBigonMeasuredFanRoot.Cap := prodBitEncoding unaryNatBitEncoding Outer
abbrev BlackBigonMeasuredFanRoot.Work := prodBitEncoding Cap Commands
abbrev BlackBigonMeasuredFanRoot.Plan := prodBitEncoding Work Pair_blackBigonMeasuredFanRoot
abbrev Input_blackBigonMeasuredFanRoot := prodBitEncoding Given Before

/-- Each printed cut of either control receives its root-end row
at the original live corner names. -/
def blackBigonStackRootEndOrdersProgram : Program (BlackBigonStackReplayOutput × List ℕ)
    (List (List Bool) × List (List Bool)) (prodBitEncoding Receipt Names_blackBigonMeasuredFanRoot) (prodBitEncoding Orders Orders) := by
  let printed := projectFirst Receipt Names_blackBigonMeasuredFanRoot
  let visits := (projectSecond blackBigonProjectedReplayOutputBits
      (prodBitEncoding Names_blackBigonMeasuredFanRoot (prodBitEncoding Visits Visits))).comp printed
  let keys := (projectSecond Names_blackBigonMeasuredFanRoot (prodBitEncoding Visits Visits)).comp visits
  let row := (mapFramedList (constant N_blackBigonMeasuredFanRoot boolBitEncoding false)).comp (projectSecond Receipt Names_blackBigonMeasuredFanRoot)
  let emit := retainedWordRow (projectFirst Order Pair_blackBigonMeasuredFanRoot)
  let front := emit.comp (row.fanout ((projectFirst Visits Visits).comp keys))
  let rear := emit.comp (row.fanout ((projectSecond Visits Visits).comp keys))
  exact front.fanout rear

abbrev BlackBigonMeasuredFanRoot.Fan := listBitEncoding physicalRootPortBits

def bothPhysicalFans : Program (FieldedCheckerboardStep × (RootRoster × ℕ))
    (List DecoratedRootSlot) Clock Fan := by
  let step := projectFirst Step (prodBitEncoding Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot)
  let rest := projectSecond Step (prodBitEncoding Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot)
  let roots := (projectFirst Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot).comp rest
  let next := (projectSecond Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot).comp rest
  let marks := blackBigonProjectedMarksProgram.comp step
  let read (mark : Program _ _ Clock Mark) :=
    blackBigonOneStripFanProgram.comp ((mark.fanout roots).fanout (step.fanout next))
  exact (appendFramedList physicalRootPortBits).comp
    ((read ((projectFirst Mark Mark).comp marks)).fanout (read ((projectSecond Mark Mark).comp marks)))

/-- The input of the measured stack fan. -/
abbrev BlackBigonMeasuredStackFanInput := (FieldedCheckerboardStep × (RootRoster × ℕ)) ×
  (BlackBigonStackReplayOutput × (List ℕ × (DecoderStripPaths × DecoderStripPaths)))

/-- The input of the measured stack fan with the root data. -/
abbrev BlackBigonMeasuredStackFanRootInput := BlackBigonMeasuredStackFanInput ×
  (BoundHostState × ((List (List ProjectedHostLocalInstruction) × List (List ProjectedHostLocalInstruction)) ×
      LiveHostSlotDirectory))

def exactBudgetFrame : Program BlackBigonFanBudgetInput
    ((ℕ × BlackBigonStackFanOuterState) × List BlackBigonStackFanCommand) blackBigonFanBudgetInputBits Work := by
  let state := projectFirst Outer (prodBitEncoding Commands Fan)
  let commands := (projectFirst Commands Fan).comp (projectSecond Outer (prodBitEncoding Commands Fan))
  exact (blackBigonFanBudgetProgram.fanout state).fanout commands

def measuredPlan : Program BlackBigonMeasuredStackFanInput
    (((ℕ × BlackBigonStackFanOuterState) × List BlackBigonStackFanCommand) × (ℕ × ℕ)) Given Plan := by
  let clock := projectFirst Clock (prodBitEncoding Receipt Corners)
  let entered := projectSecond Clock (prodBitEncoding Receipt Corners)
  let receipt := (projectFirst Receipt Corners).comp entered
  let lives := (projectSecond Receipt Corners).comp entered
  let corners := (projectFirst Names_blackBigonMeasuredFanRoot Paths).comp lives
  let paths := (projectSecond Names_blackBigonMeasuredFanRoot Paths).comp lives
  let order := blackBigonStackRootEndOrdersProgram.comp (receipt.fanout corners)
  let step := (projectFirst Step (prodBitEncoding Roots_blackBigonMeasuredFanRoot N_blackBigonMeasuredFanRoot)).comp clock
  let commands := blackBigonStackFanCommandsProgram.comp ((step.fanout receipt).fanout order)
  let reg := (projectFirst Names_blackBigonMeasuredFanRoot (prodBitEncoding Visits Visits)).comp
    ((projectSecond blackBigonProjectedReplayOutputBits (prodBitEncoding Names_blackBigonMeasuredFanRoot (prodBitEncoding Visits Visits))).comp
        receipt)
  let wordWithRoots := prodBitEncoding addressedWordBits Pair_blackBigonMeasuredFanRoot
  let bindings := listBitEncoding archivedHostLeafPathBits
  let rawGroup := prodBitEncoding (prodBitEncoding wordWithRoots Names_blackBigonMeasuredFanRoot) bindings
  let grouped := (projectFirst rawGroup (prodBitEncoding Names_blackBigonMeasuredFanRoot (prodBitEncoding Visits Visits))).comp receipt
  let root := (projectFirst wordWithRoots Names_blackBigonMeasuredFanRoot).comp ((projectFirst (prodBitEncoding wordWithRoots Names_blackBigonMeasuredFanRoot)
      bindings).comp grouped)
  let word := (projectFirst addressedWordBits Pair_blackBigonMeasuredFanRoot).comp root
  let handles := (projectSecond addressedWordBits Pair_blackBigonMeasuredFanRoot).comp root
  let carry := (word.fanout corners).fanout (((projectFirst Path_blackBigonMeasuredFanRoot Path_blackBigonMeasuredFanRoot).comp paths).fanout reg)
  let initial := (clock.fanout ((optionSome blackBigonStackFanCarryBits).comp carry)).fanout ((projectSecond Path_blackBigonMeasuredFanRoot
      Path_blackBigonMeasuredFanRoot).comp paths)
  let budget := exactBudgetFrame.comp (initial.fanout (commands.fanout (bothPhysicalFans.comp clock)))
  exact budget.fanout handles

attribute [local irreducible] blackBigonStackRootEndOrdersProgram blackBigonFanBudgetProgram
  blackBigonStackFanCommandsProgram blackBigonStackFanFoldRootProgram blackBigonProjectedMarksProgram
      blackBigonOneStripFanProgram

/-- Run the grouped fan and root writer using the measured
allowance and visits of the same two original control rows. -/
def blackBigonMeasuredStackFanRootProgram : Program BlackBigonMeasuredStackFanRootInput
    (Option BlackBigonStackFanRootOutput) Input_blackBigonMeasuredFanRoot (optionBitEncoding blackBigonStackFanRootOutputBits) := by
  let planned := measuredPlan.comp (projectFirst Given Before)
  let retain := projectSecond Given Before
  let first := (projectFirst Work Pair_blackBigonMeasuredFanRoot).comp (projectFirst Plan Before)
  let handles := (projectSecond Work Pair_blackBigonMeasuredFanRoot).comp (projectFirst Plan Before)
  let mounted := (first.fanout (handles.fanout (projectSecond Plan Before))).comp (planned.fanout retain)
  exact blackBigonStackFanFoldRootProgram.comp mounted

end SymPlGH.Record
