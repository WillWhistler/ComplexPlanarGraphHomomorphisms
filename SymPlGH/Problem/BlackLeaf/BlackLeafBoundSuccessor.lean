module

public import SymPlGH.Problem.Chronological.ChronologicalBlackLeafBaseGroup
public import SymPlGH.Problem.Native.NativeBlackLeafTipGroup
public import SymPlGH.Problem.Selected.SelectedHostArchive
public import SymPlGH.Problem.Numbered.NumberedRootShoreProgram

/-!
# Attach the paid black-leaf groups to the numbered state

The selected tip bases the departing host contour. The opposite
group is saved at the retained base, at the same free decoder
index written by the numbered root roster.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted SymPlGH.Record.BoundHostSlot

abbrev N_blackLeafBoundSuccessor := natBitEncoding
abbrev B_blackLeafBoundSuccessor := boolBitEncoding
abbrev Pair_blackLeafBoundSuccessor := prodBitEncoding N_blackLeafBoundSuccessor N_blackLeafBoundSuccessor
abbrev BlackLeafBlackLeafBoundSuccessor.Step := fieldedCheckerboardStepBits
open BlackLeafBlackLeafBoundSuccessor
abbrev BlackLeafBlackLeafBoundSuccessor.Clock := prodBitEncoding Step N_blackLeafBoundSuccessor
abbrev Word_blackLeafBoundSuccessor := boundHostWordBits
abbrev BlackLeafBlackLeafBoundSuccessor.Hosts := boundHostRosterBits
abbrev BlackLeafBlackLeafBoundSuccessor.Slot := boundHostSlotBits
abbrev State_blackLeafBoundSuccessor := boundHostStateBits
abbrev BlackLeafBlackLeafBoundSuccessor.Roots := rootRosterBits
abbrev BlackLeafBlackLeafBoundSuccessor.Handles := listBitEncoding N_blackLeafBoundSuccessor
abbrev BlackLeafBlackLeafBoundSuccessor.Tags := listBitEncoding B_blackLeafBoundSuccessor
abbrev BlackLeafBlackLeafBoundSuccessor.Read := prodBitEncoding Word_blackLeafBoundSuccessor Hosts

def tipAnchorProgram : Program (FieldedCheckerboardStep × ℕ) BoundHostSlot Clock Slot := by
  let marks := blackLeafStepBasePortsProgram.comp (projectFirst Step N_blackLeafBoundSuccessor)
  let tip := (projectFirst N_blackLeafBoundSuccessor Pair_blackLeafBoundSuccessor).comp marks
  exact (sumInl checkerboardSocketPairBits (sumBitEncoding N_blackLeafBoundSuccessor N_blackLeafBoundSuccessor)).comp
    (checkerboardBlackSocketPairProgram.comp ((projectSecond Step N_blackLeafBoundSuccessor).fanout tip))

/-- Select the full old host and put the original retiring
tip first. All other live host rows are kept in place. -/
def blackLeafBoundHostWindowProgram :
    Program ((FieldedCheckerboardStep × ℕ) × List (List BoundHostSlot))
      (List BoundHostSlot × List (List BoundHostSlot)) (prodBitEncoding Clock Hosts) Read := by
  let input := prodBitEncoding Clock Hosts
  let anchor := tipAnchorProgram.comp (projectFirst Clock Hosts)
  let hosts := projectSecond Clock Hosts
  let chosen := (rootWordContainingPortProgram Slot).comp (anchor.fanout hosts)
  let contour := (consFramedList Slot).comp (anchor.fanout ((degreeTwoPhysicalVisitsProgram Slot).comp
    (chosen.fanout anchor)))
  let others := retainedFramedFilter input Word_blackLeafBoundSuccessor hosts (by
    let marked := anchor.comp (projectFirst input Word_blackLeafBoundSuccessor)
    let row := projectSecond input Word_blackLeafBoundSuccessor
    exact (ofFiniteDomain B_blackLeafBoundSuccessor B_blackLeafBoundSuccessor Bool.not).comp ((rootWordHasPortProgram Slot).comp (marked.fanout row)))
  exact contour.fanout others

/-- The input of the bound successor. -/
abbrev BlackLeafBoundSuccessorInput := SelectedHostRecipeInput × ((ℕ × ℕ) × List ℕ)

/-- The bit encoding of `BlackLeafBoundSuccessorInput`. -/
abbrev blackLeafBoundSuccessorInputBits : BitEncoding BlackLeafBoundSuccessorInput :=
  prodBitEncoding selectedHostRecipeInputBits (prodBitEncoding Pair_blackLeafBoundSuccessor Handles)

/-- The based old host, its retiring shore group, and the live
numbered successor with its current bindings. -/
abbrev BlackLeafBoundSuccessor :=
  ((List BoundHostSlot × ℕ) × NumberedRootRoster) × BoundHostState

/-- The bit encoding of `BlackLeafBoundSuccessor`. -/
abbrev blackLeafBoundSuccessorBits : BitEncoding BlackLeafBoundSuccessor :=
  prodBitEncoding (prodBitEncoding (prodBitEncoding Word_blackLeafBoundSuccessor N_blackLeafBoundSuccessor) numberedRootRosterBits) State_blackLeafBoundSuccessor

/-- Keep the decoder handles produced by the paid local replay,
and install the retained group at the new base occurrence. -/
def blackLeafBoundSuccessorProgram :
    Program BlackLeafBoundSuccessorInput BlackLeafBoundSuccessor blackLeafBoundSuccessorInputBits
      blackLeafBoundSuccessorBits := by
  let paidBits := prodBitEncoding Pair_blackLeafBoundSuccessor Handles
  let selected := projectFirst selectedHostRecipeInputBits paidBits
  let paid := projectSecond selectedHostRecipeInputBits paidBits
  let clock := (projectFirst Clock (prodBitEncoding Roots State_blackLeafBoundSuccessor)).comp selected
  let step := (projectFirst Step N_blackLeafBoundSuccessor).comp clock
  let old := (projectSecond Clock (prodBitEncoding Roots State_blackLeafBoundSuccessor)).comp selected
  let roots := (projectFirst Roots State_blackLeafBoundSuccessor).comp old
  let state := (projectSecond Roots State_blackLeafBoundSuccessor).comp old
  let storage := (projectFirst hostOccurrenceStorageBits Hosts).comp state
  let hosts := (projectSecond hostOccurrenceStorageBits Hosts).comp state
  let window := blackLeafBoundHostWindowProgram.comp (clock.fanout hosts)
  let departed := (projectFirst Word_blackLeafBoundSuccessor Hosts).comp window
  let remaining := (projectSecond Word_blackLeafBoundSuccessor Hosts).comp window
  let groups := (projectFirst Pair_blackLeafBoundSuccessor Handles).comp paid
  let handles := (projectSecond Pair_blackLeafBoundSuccessor Handles).comp paid
  let tip := blackLeafTipHostGroupProgram.comp (step.fanout groups)
  let installed := blackLeafBaseGroupProgram.comp ((step.fanout groups).fanout (handles.fanout roots))
  let bindings := (projectFirst Handles Roots).comp installed
  let nextRoots := ((projectSecond Handles Roots).comp installed).fanout
    ((lengthFramedList N_blackLeafBoundSuccessor).comp bindings)
  let oldDir := (projectFirst rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let oldTags := (projectSecond Handles Tags).comp oldDir
  let passages := (projectSecond rootFringeDirectoryBits (listBitEncoding hostPassageBindingBits)).comp storage
  let tags := (appendFramedList B_blackLeafBoundSuccessor).comp (oldTags.fanout (fieldedCheckerboardRootShoreWritesProgram.comp step))
  let successor := ((bindings.fanout tags).fanout passages).fanout remaining
  exact ((departed.fanout tip).fanout nextRoots).fanout successor

attribute [local irreducible] blackLeafStepBasePortsProgram blackLeafBaseGroupProgram
  blackLeafBoundHostWindowProgram fieldedCheckerboardNumberedRootMoveProgram fieldedCheckerboardRootShoreWritesProgram

end SymPlGH.Record
