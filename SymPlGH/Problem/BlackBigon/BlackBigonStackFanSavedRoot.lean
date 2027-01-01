module

public import SymPlGH.Problem.BlackBigon.BlackBigonStackFanRootHandoff
public import SymPlGH.Problem.Projected.ProjectedArchiveCornerProgram

/-!
# Read the current root at an original flag within a saved passage

The placed projected host locates the original flag. Its root layout
reads the successor roster and the two folded path banks at that
flag, independently of the old top-level physical slot spelling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured

abbrev N_blackBigonStackFanSavedRoot := natBitEncoding
abbrev BlackBigonStackFanSavedRoot.Names := listBitEncoding N_blackBigonStackFanSavedRoot
open BlackBigonStackFanSavedRoot
abbrev Rows_blackBigonStackFanSavedRoot := listBitEncoding (listBitEncoding projectedHostLocalInstructionBits)
private abbrev Banks := prodBitEncoding Rows_blackBigonStackFanSavedRoot Rows_blackBigonStackFanSavedRoot
abbrev BlackBigonStackFanSavedRoot.Mark := liveHostProjectorMarkBits
abbrev Query_blackBigonStackFanSavedRoot := prodBitEncoding N_blackBigonStackFanSavedRoot Mark
abbrev BlackBigonStackFanSavedRoot.Result := blackBigonStackFanRootOutputBits
abbrev Mixed := blackBigonMixedSuccessorBits
abbrev Path_blackBigonStackFanSavedRoot := decoderStripPathsBits
abbrev BlackBigonStackFanSavedRoot.Paths := prodBitEncoding Path_blackBigonStackFanSavedRoot Path_blackBigonStackFanSavedRoot
abbrev BlackBigonStackFanSavedRoot.Binds := prodBitEncoding Names (prodBitEncoding Names Paths)
abbrev BlackBigonStackFanSavedRoot.Grafted := prodBitEncoding Mixed (prodBitEncoding N_blackBigonStackFanSavedRoot Rows_blackBigonStackFanSavedRoot)
abbrev Roots_blackBigonStackFanSavedRoot := rootRosterBits
abbrev State_blackBigonStackFanSavedRoot := boundHostStateBits
abbrev BlackBigonStackFanSavedRoot.Steps := listBitEncoding projectedHostCornerStepBits
abbrev BlackBigonStackFanSavedRoot.Position := prodBitEncoding N_blackBigonStackFanSavedRoot Steps
abbrev BlackBigonStackFanSavedRoot.Layout := archivedHostLocalSlotBits
abbrev BlackBigonStackFanSavedRoot.Front := prodBitEncoding Result Rows_blackBigonStackFanSavedRoot
abbrev Input_blackBigonStackFanSavedRoot := prodBitEncoding Front Query_blackBigonStackFanSavedRoot

/-- The output of the saved-root read. -/
abbrev BlackBigonStackFanSavedRootOutput := (ℕ × (ℕ × (ℕ × List ProjectedHostCornerStep))) × ArchivedHostLocalSlot
/-- The bit encoding of `BlackBigonStackFanSavedRootOutput`. -/
abbrev blackBigonStackFanSavedRootOutputBits : BitEncoding BlackBigonStackFanSavedRootOutput :=
  prodBitEncoding (prodBitEncoding N_blackBigonStackFanSavedRoot (prodBitEncoding N_blackBigonStackFanSavedRoot Position)) Layout

/-- Locate the original flag in the resolved live bank, then read
its current layout from the folded root bindings. -/
def blackBigonStackFanSavedRootProgram :
    Program ((BlackBigonStackFanRootOutput × List (List ProjectedHostLocalInstruction)) × (ℕ × LiveHostProjectorMark))
      (Option BlackBigonStackFanSavedRootOutput) Input_blackBigonStackFanSavedRoot (optionBitEncoding blackBigonStackFanSavedRootOutputBits) := by
  let front := projectFirst Front Query_blackBigonStackFanSavedRoot
  let query := projectSecond Front Query_blackBigonStackFanSavedRoot
  let negative := (projectFirst N_blackBigonStackFanSavedRoot Mark).comp query
  let mark := (projectSecond N_blackBigonStackFanSavedRoot Mark).comp query
  let next := (projectFirst Result Rows_blackBigonStackFanSavedRoot).comp front
  let old := (projectSecond Result Rows_blackBigonStackFanSavedRoot).comp front
  let grafted := (projectFirst Grafted Binds).comp next
  let savedIndex := (projectSecond Mixed (prodBitEncoding N_blackBigonStackFanSavedRoot Rows_blackBigonStackFanSavedRoot)).comp grafted
  let live := (projectSecond N_blackBigonStackFanSavedRoot Rows_blackBigonStackFanSavedRoot).comp savedIndex
  let boards := old.fanout live
  let index := projectedLiveHostIndexProgram.comp (boards.fanout mark)
  let owner := add.comp (((lengthFramedList (listBitEncoding projectedHostLocalInstructionBits)).comp old).fanout index)
  let archive := (appendFramedList (listBitEncoding projectedHostLocalInstructionBits)).comp boards
  let loc := projectedHostArchiveCornerProgram.comp (archive.fanout (owner.fanout mark))
  let mixed := (projectFirst Mixed (prodBitEncoding N_blackBigonStackFanSavedRoot Rows_blackBigonStackFanSavedRoot)).comp grafted
  let retained := (projectSecond addressedWordBits (prodBitEncoding Roots_blackBigonStackFanSavedRoot State_blackBigonStackFanSavedRoot)).comp
    ((projectFirst (prodBitEncoding addressedWordBits (prodBitEncoding Roots_blackBigonStackFanSavedRoot State_blackBigonStackFanSavedRoot)) liveHostSlotDirectoryBits).comp
        mixed)
  let roots := (projectFirst Roots_blackBigonStackFanSavedRoot State_blackBigonStackFanSavedRoot).comp retained
  let storage := (projectFirst hostOccurrenceStorageBits boundHostRosterBits).comp ((projectSecond Roots_blackBigonStackFanSavedRoot State_blackBigonStackFanSavedRoot).comp
      retained)
  let bindings := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let paths := (projectSecond Names Paths).comp ((projectSecond Names (prodBitEncoding Names Paths)).comp
    ((projectSecond Grafted Binds).comp next))
  let site := checkerboardBlackSocketPairProgram.comp (negative.fanout ((projectSecond boolBitEncoding N_blackBigonStackFanSavedRoot).comp mark))
  let layout := liveCornerLayoutAtProgram.comp (((roots.fanout bindings).fanout paths).fanout site)
  let position := index.fanout (owner.fanout ((optionGetD Position (0,[])).comp loc))
  let reply := blackBigonStackFanSavedRootOutputBits
  exact (selectByBool (optionBitEncoding reply)).comp (((optionIsSome Position).comp loc).fanout
    (((optionSome reply).comp (position.fanout layout)).fanout (constant Input_blackBigonStackFanSavedRoot (optionBitEncoding reply) none)))

attribute [local irreducible] projectedLiveHostIndexProgram projectedHostArchiveCornerProgram liveCornerLayoutAtProgram

end SymPlGH.Record
