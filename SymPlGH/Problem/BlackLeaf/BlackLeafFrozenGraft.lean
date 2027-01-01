module

public import SymPlGH.Problem.BlackLeaf.BlackLeafFrozenStackAtCut
public import SymPlGH.Problem.BoundHostArchiveCensus
public import Mathlib.Data.List.Perm.Subperm
/-!
# Graft the surviving group from the frozen black-leaf replay

The paid output keeps its original tip. The fresh base binding uses
the other group on the same word table, and the erased host rows and
their two archives are carried to the next cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.TwoSorted SymPlGH.TwoSorted.NativeFringeEntry

abbrev N_blackLeafFrozenGraft := natBitEncoding
abbrev Names_blackLeafFrozenGraft := listBitEncoding N_blackLeafFrozenGraft
abbrev Pair_blackLeafFrozenGraft := prodBitEncoding N_blackLeafFrozenGraft N_blackLeafFrozenGraft
abbrev BlackLeafFrozenGraft.Step := fieldedCheckerboardStepBits
open BlackLeafFrozenGraft
abbrev Roots_blackLeafFrozenGraft := rootRosterBits
abbrev BlackLeafFrozenGraft.Dir := rootFringeDirectoryBits
abbrev BlackLeafFrozenGraft.Passages := listBitEncoding hostPassageBindingBits
abbrev State_blackLeafFrozenGraft := boundHostStateBits
abbrev Rows_blackLeafFrozenGraft := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
abbrev Raw_blackLeafFrozenGraft := listBitEncoding (listBitEncoding archivedHostLocalInstructionBits)
abbrev BlackLeafFrozenGraft.Banks := prodBitEncoding Raw_blackLeafFrozenGraft Rows_blackLeafFrozenGraft
abbrev BlackLeafFrozenGraft.Kept := prodBitEncoding State_blackLeafFrozenGraft Rows_blackLeafFrozenGraft
abbrev BlackLeafFrozenGraft.Frozen := blackLeafResolvedFreezeOutputBits
abbrev BlackLeafFrozenGraft.Paid := blackLeafStackRuntimeOutputBits
abbrev RootClock := prodBitEncoding Step Roots_blackLeafFrozenGraft
abbrev BlackLeafFrozenGraft.Mount := prodBitEncoding Frozen RootClock
abbrev Input_blackLeafFrozenGraft := blackLeafFrozenStackInputBits
abbrev Context_blackLeafFrozenGraft := liveCornerLiteralRootInputBits
abbrev BlackLeafFrozenGraft.Request := blackLeafResolvedFreezeInputBits Context_blackLeafFrozenGraft
abbrev Words_blackLeafFrozenGraft := prodBitEncoding groupedWordStateBits Names_blackLeafFrozenGraft

/-- The output of the frozen graft. -/
abbrev BlackLeafFrozenGraftOutput := BlackLeafStackRuntimeOutput × (RootRoster × BlackLeafResolvedFreezeOutput)

/-- The bit encoding of `BlackLeafFrozenGraftOutput`. -/
abbrev blackLeafFrozenGraftOutputBits : BitEncoding BlackLeafFrozenGraftOutput :=
  prodBitEncoding Paid (prodBitEncoding Roots_blackLeafFrozenGraft Frozen)

def graftFrozenLeaf : Program (BlackLeafStackRuntimeOutput ×
    (BlackLeafResolvedFreezeOutput × (FieldedCheckerboardStep × RootRoster)))
    (RootRoster × BlackLeafResolvedFreezeOutput) (prodBitEncoding Paid Mount) (prodBitEncoding Roots_blackLeafFrozenGraft Frozen) := by
  let source := projectSecond Paid Mount
  let paid := projectFirst Paid Mount
  let clock := (projectSecond Frozen RootClock).comp source
  let step := (projectFirst Step Roots_blackLeafFrozenGraft).comp clock
  let roots := (projectSecond Step Roots_blackLeafFrozenGraft).comp clock
  let frozen := (projectFirst Frozen RootClock).comp source
  let retired := (projectFirst (prodBitEncoding N_blackLeafFrozenGraft Kept) Banks).comp frozen
  let index := (projectFirst N_blackLeafFrozenGraft Kept).comp retired
  let kept := (projectSecond N_blackLeafFrozenGraft Kept).comp retired
  let state := (projectFirst State_blackLeafFrozenGraft Rows_blackLeafFrozenGraft).comp kept
  let hosts := (projectSecond hostOccurrenceStorageBits boundHostRosterBits).comp state
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp state
  let directory := (projectFirst Dir Passages).comp storage
  let passages := (projectSecond Dir Passages).comp storage
  let shores := listBitEncoding boolBitEncoding
  let handles := (projectFirst Names_blackLeafFrozenGraft shores).comp directory
  let tags := (projectSecond Names_blackLeafFrozenGraft shores).comp directory
  let visits := listBitEncoding Pair_blackLeafFrozenGraft
  let visitBank := prodBitEncoding Names_blackLeafFrozenGraft (prodBitEncoding visits visits)
  let replay := (projectFirst blackBigonStackRetainedOutputBits blackLeafNumberedTipBits).comp paid
  let prepared := (projectFirst blackBigonStackReplayOutputBits blackBigonStackRetainedArcBits).comp replay
  let grouped := (projectFirst blackBigonProjectedReplayOutputBits visitBank).comp prepared
  let entries := (projectFirst sortedFringeGroupedStateBits (listBitEncoding archivedHostLeafPathBits)).comp grouped
  let pairs := (projectFirst (prodBitEncoding addressedWordBits Pair_blackLeafFrozenGraft) Names_blackLeafFrozenGraft).comp entries
  let groups := (projectSecond addressedWordBits Pair_blackLeafFrozenGraft).comp pairs
  let base := blackLeafBaseGroupProgram.comp ((step.fanout groups).fanout (handles.fanout roots))
  let nextRoots := (projectSecond Names_blackLeafFrozenGraft Roots_blackLeafFrozenGraft).comp base
  let nextTags := (appendFramedList boolBitEncoding).comp (tags.fanout
      (fieldedCheckerboardRootShoreWritesProgram.comp step))
  let nextStore := (((projectFirst Names_blackLeafFrozenGraft Roots_blackLeafFrozenGraft).comp base).fanout nextTags).fanout passages
  let nextState := nextStore.fanout hosts
  let next := (index.fanout (nextState.fanout ((projectSecond State_blackLeafFrozenGraft Rows_blackLeafFrozenGraft).comp kept))).fanout
    ((projectSecond (prodBitEncoding N_blackLeafFrozenGraft Kept) Banks).comp frozen)
  exact nextRoots.fanout next

attribute [local irreducible] blackLeafBaseGroupProgram fieldedCheckerboardRootShoreWritesProgram
  blackLeafFrozenStackRuntimeProgram

/-- Install the surviving group on the actual output of a single
freeze and stack replay, retaining the numbered tip receipt. -/
def blackLeafFrozenGraftProgram : Program BlackLeafFrozenStackInput (Option BlackLeafFrozenGraftOutput)
    Input_blackLeafFrozenGraft (optionBitEncoding blackLeafFrozenGraftOutputBits) := by
  let runtime := blackLeafFrozenStackRuntimeProgram
  let result := prodBitEncoding Frozen (optionBitEncoding Paid)
  let retained := prodBitEncoding result Input_blackLeafFrozenGraft
  let replay := projectFirst result Input_blackLeafFrozenGraft
  let frozen := (projectFirst Frozen (optionBitEncoding Paid)).comp replay
  let paid := (projectSecond Frozen (optionBitEncoding Paid)).comp replay
  let source := (projectFirst Request Words_blackLeafFrozenGraft).comp (projectSecond result Input_blackLeafFrozenGraft)
  let old := prodBitEncoding State_blackLeafFrozenGraft (prodBitEncoding Rows_blackLeafFrozenGraft Rows_blackLeafFrozenGraft)
  let raw := prodBitEncoding Raw_blackLeafFrozenGraft Context_blackLeafFrozenGraft
  let command := (projectFirst (prodBitEncoding Step old) raw).comp source
  let step := (projectFirst Step old).comp command
  let ctx := (projectSecond Raw_blackLeafFrozenGraft Context_blackLeafFrozenGraft).comp ((projectSecond (prodBitEncoding Step old) raw).comp source)
  let layout := (projectSecond N_blackLeafFrozenGraft liveCornerLayoutInputBits).comp ctx
  let paths := prodBitEncoding decoderStripPathsBits decoderStripPathsBits
  let roots := (projectFirst Roots_blackLeafFrozenGraft Dir).comp ((projectFirst (prodBitEncoding Roots_blackLeafFrozenGraft Dir) paths).comp layout)
  let mount : Program _ _ retained Mount := frozen.fanout (step.fanout roots)
  exact ((mapOptionWithRetained graftFrozenLeaf default).comp (paid.fanout mount)).comp
    (runtime.fanout (Program.identity Input_blackLeafFrozenGraft))

attribute [local irreducible] blackLeafFrozenGraftProgram

end SymPlGH.Record
