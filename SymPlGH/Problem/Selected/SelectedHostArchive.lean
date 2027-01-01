module

public import SymPlGH.Problem.BoundHostStateRead
public import SymPlGH.Problem.BoundHostRecipeLookup
public import SymPlGH.Problem.Chronological.ChronologicalDegreeTwoRootReplay
public import SymPlGH.Problem.Fielded.FieldedRootRosterReplay

/-!
# Save the selected physical degree-two host recipe

The same two original flags that edit the host locate its transferred
subtree. The centre's root contour and the ordered host slots are
printed together. Other saved passages keep their owner references.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

/-- The selected centre's old root and the exact read of the host
slots between the two controls. -/
abbrev SelectedHostRecipe :=
  List DecoratedRootSlot × List (BoundHostSlot × Option BoundHostOccurrence)

/-- The bit encoding of `SelectedHostRecipe`. -/
abbrev selectedHostRecipeBits : BitEncoding SelectedHostRecipe :=
  prodBitEncoding (listBitEncoding physicalRootPortBits)
    (listBitEncoding (prodBitEncoding boundHostSlotBits (optionBitEncoding boundHostOccurrenceBits)))

abbrev N_selectedHostArchive := natBitEncoding
abbrev SelectedSelectedHostArchive.Step := fieldedCheckerboardStepBits
open SelectedSelectedHostArchive
abbrev SelectedSelectedHostArchive.Clock := prodBitEncoding Step N_selectedHostArchive
private abbrev Word := boundHostWordBits
abbrev SelectedSelectedHostArchive.Hosts := boundHostRosterBits
abbrev SelectedSelectedHostArchive.Stored := hostOccurrenceStorageBits
abbrev SelectedSelectedHostArchive.Slot := boundHostSlotBits
abbrev SelectedSelectedHostArchive.Root := listBitEncoding physicalRootPortBits
abbrev SelectedSelectedHostArchive.Roots := rootRosterBits
abbrev State_selectedHostArchive := boundHostStateBits
abbrev SelectedSelectedHostArchive.Recipe := selectedHostRecipeBits

/-- The input of the selected host recipe: the fielded step with a handle, the root roster and the
    bound host state. -/
abbrev SelectedHostRecipeInput := (FieldedCheckerboardStep × ℕ) × (RootRoster × BoundHostState)

/-- The bit encoding of `SelectedHostRecipeInput`. -/
abbrev selectedHostRecipeInputBits : BitEncoding SelectedHostRecipeInput :=
  prodBitEncoding Clock (prodBitEncoding Roots State_selectedHostArchive)

/-- Read the centre and host arc directly from the same numbered
controls and live rosters used by the transition. -/
def degreeTwoSelectedHostRecipeProgram : Program SelectedHostRecipeInput SelectedHostRecipe
    selectedHostRecipeInputBits Recipe := by
  let command := projectFirst Clock (prodBitEncoding Roots State_selectedHostArchive)
  let step := (projectFirst Step N_selectedHostArchive).comp command
  let negative := (projectSecond Step N_selectedHostArchive).comp command
  let old := projectSecond Clock (prodBitEncoding Roots State_selectedHostArchive)
  let roots := (projectFirst Roots State_selectedHostArchive).comp old
  let host := (projectSecond Roots State_selectedHostArchive).comp old
  let storage := (projectFirst Stored Hosts).comp host
  let rows := (projectSecond Stored Hosts).comp host
  let socket (read : Program FieldedCheckerboardStep ℕ Step N_selectedHostArchive) :=
    (sumInl checkerboardSocketPairBits (sumBitEncoding N_selectedHostArchive N_selectedHostArchive)).comp
      (checkerboardBlackSocketPairProgram.comp (negative.fanout (read.comp step)))
  let first := socket degreeTwoStepAnchorProgram
  let last := socket degreeTwoStepFollowingHostProgram
  let row := (rootWordContainingPortProgram Slot).comp (first.fanout rows)
  let opened := (degreeTwoPhysicalVisitsProgram Slot).comp (row.fanout first)
  let stop := (firstIndexFramedList Slot).comp (last.fanout opened)
  let inside := (takeFramedList Slot).comp (stop.fanout opened)
  let centre := (projectFirst Root Roots).comp (degreeTwoStepRootRosterProgram.comp (step.fanout roots))
  exact centre.fanout (boundHostWordOccurrenceProgram.comp (storage.fanout inside))

attribute [local irreducible] degreeTwoStepAnchorProgram degreeTwoStepFollowingHostProgram
  degreeTwoStepRootRosterProgram boundHostWordOccurrenceProgram

end SymPlGH.Record
