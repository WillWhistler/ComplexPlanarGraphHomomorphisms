module

public import SymPlGH.Problem.Selected.SelectedHostArchive

/-!
# Append the archive at the same degree-two move

The former host interval is saved once, beside its whole word
handle, at the actual owner address installed by the host splice.
The moved root is read from the live root writer.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- An archive of selected host recipes. -/
abbrev SelectedHostArchive := List (ℕ × SelectedHostRecipe)

/-- The bit encoding of `SelectedHostArchive`. -/
abbrev selectedHostArchiveBits : BitEncoding SelectedHostArchive :=
  listBitEncoding (prodBitEncoding natBitEncoding selectedHostRecipeBits)

abbrev N_archiveDegreeTwoReplay := natBitEncoding
abbrev ArchiveDegreeTwoReplay.Step := fieldedCheckerboardStepBits
open ArchiveDegreeTwoReplay
abbrev ArchiveDegreeTwoReplay.Command := prodBitEncoding Step N_archiveDegreeTwoReplay
abbrev State_archiveDegreeTwoReplay := boundHostStateBits
abbrev ArchiveDegreeTwoReplay.Roots := rootRosterBits
abbrev ArchiveDegreeTwoReplay.Root := listBitEncoding physicalRootPortBits
abbrev ArchiveDegreeTwoReplay.Archive := selectedHostArchiveBits
abbrev ArchiveDegreeTwoReplay.Recipe := selectedHostRecipeBits
private abbrev Slot := boundHostSlotBits
abbrev ArchiveDegreeTwoReplay.Stored := hostOccurrenceStorageBits
abbrev ArchiveDegreeTwoReplay.Hosts := boundHostRosterBits
abbrev ArchiveDegreeTwoReplay.Owner := listBitEncoding hostPassageBindingBits

/-- The input of the archived degree-two move. -/
abbrev ArchivedDegreeTwoInput (Name : Type) :=
  SelectedHostRecipeInput × (SelectedHostArchive × MeasuredHostIntervalInput Name)

/-- The bit encoding of `ArchivedDegreeTwoInput Name`. -/
abbrev archivedDegreeTwoInputBits {Name : Type} (encoding : BitEncoding Name) :
    BitEncoding (ArchivedDegreeTwoInput Name) :=
  prodBitEncoding selectedHostRecipeInputBits (prodBitEncoding Archive (measuredHostIntervalBits encoding))

/-- The output of the archived degree-two move. -/
abbrev ArchivedDegreeTwoOutput :=
  RootRoster × ((AddressedWord × BoundHostState) × SelectedHostArchive)

/-- The bit encoding of `ArchivedDegreeTwoOutput`. -/
abbrev archivedDegreeTwoOutputBits : BitEncoding ArchivedDegreeTwoOutput :=
  prodBitEncoding Roots (prodBitEncoding (prodBitEncoding addressedWordBits State_archiveDegreeTwoReplay) Archive)

variable {Name : Type} [BEq Name] [LawfulBEq Name] (encoding : BitEncoding Name)

def archiveWordHandle : Program BoundHostOccurrence ℕ boundHostOccurrenceBits N_archiveDegreeTwoReplay :=
  twoWaySumProgram (constant (prodBitEncoding boolBitEncoding N_archiveDegreeTwoReplay) N_archiveDegreeTwoReplay 0)
    ((projectSecond N_archiveDegreeTwoReplay N_archiveDegreeTwoReplay).comp
      (projectFirst (prodBitEncoding N_archiveDegreeTwoReplay N_archiveDegreeTwoReplay) (prodBitEncoding boolBitEncoding (prodBitEncoding N_archiveDegreeTwoReplay N_archiveDegreeTwoReplay))))

/-- The next owner is the actual append position of the archive.
The saved handle is read back from the newly installed host slot. -/
def degreeTwoStepArchivedReplayProgram : Program (ArchivedDegreeTwoInput Name) ArchivedDegreeTwoOutput
    (archivedDegreeTwoInputBits encoding) archivedDegreeTwoOutputBits := by
  let measuredBits := measuredHostIntervalBits encoding
  let tail := prodBitEncoding Archive measuredBits
  let live := projectFirst selectedHostRecipeInputBits tail
  let remaining := projectSecond selectedHostRecipeInputBits tail
  let archive := (projectFirst Archive measuredBits).comp remaining
  let measured := (projectSecond Archive measuredBits).comp remaining
  let source := (projectSecond Command (prodBitEncoding Roots State_archiveDegreeTwoReplay)).comp live
  let clock := (projectFirst Command (prodBitEncoding Roots State_archiveDegreeTwoReplay)).comp live
  let step := (projectFirst Step N_archiveDegreeTwoReplay).comp clock
  let roots := (projectFirst Roots State_archiveDegreeTwoReplay).comp source
  let host := (projectSecond Roots State_archiveDegreeTwoReplay).comp source
  let oldStore := (projectFirst Stored Hosts).comp host
  let owner := (lengthFramedList (prodBitEncoding N_archiveDegreeTwoReplay Recipe)).comp archive
  let replay := (degreeTwoStepBoundHostReplayProgram encoding).comp
    ((clock.fanout (owner.fanout host)).fanout measured)
  let afterStore := (projectFirst Stored Hosts).comp ((projectSecond addressedWordBits State_archiveDegreeTwoReplay).comp replay)
  let oldCount := (lengthFramedList hostPassageBindingBits).comp
    ((projectSecond rootFringeDirectoryBits Owner).comp oldStore)
  let slot := (sumInr checkerboardSocketPairBits (sumBitEncoding N_archiveDegreeTwoReplay N_archiveDegreeTwoReplay)).comp ((sumInr N_archiveDegreeTwoReplay N_archiveDegreeTwoReplay).comp oldCount)
  let installed := boundHostOccurrenceProgram.comp (afterStore.fanout slot)
  let handle := archiveWordHandle.comp
    ((optionGetD boundHostOccurrenceBits (.inl (false,0))).comp installed)
  let recipe := degreeTwoSelectedHostRecipeProgram.comp live
  let record := (singletonFramedList (prodBitEncoding N_archiveDegreeTwoReplay Recipe)).comp (handle.fanout recipe)
  let append := (appendFramedList (prodBitEncoding N_archiveDegreeTwoReplay Recipe)).comp (archive.fanout record)
  let rootsNext := (projectSecond Root Roots).comp (degreeTwoStepRootRosterProgram.comp (step.fanout roots))
  exact rootsNext.fanout (replay.fanout append)

attribute [local irreducible] degreeTwoSelectedHostRecipeProgram degreeTwoStepRootRosterProgram
  degreeTwoStepBoundHostReplayProgram measuredHostIntervalProgram

end SymPlGH.Record
