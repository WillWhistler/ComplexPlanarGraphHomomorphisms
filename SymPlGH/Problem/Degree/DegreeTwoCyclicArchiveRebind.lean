module

public import SymPlGH.Problem.BoundHostRetainedPassages
public import SymPlGH.Problem.BoundHostArchiveCensus
public import Mathlib.Data.List.Perm.Subperm
public import SymPlGH.Problem.Degree.DegreeTwoCyclicBareWrite

/-!
# Rebind the physical passage census at a cyclic M2

The edited host's projected tape stores its literal factors. Its
reference row stores the physical passages for whole owners kept by
that tape, beginning with the freshly allocated middle passage.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_degreeTwoCyclicArchiveRebind := natBitEncoding
abbrev DegreeTwoCyclicArchiveRebind.Slot := boundHostSlotBits
open DegreeTwoCyclicArchiveRebind
abbrev DegreeTwoCyclicArchiveRebind.Slots := boundHostWordBits
abbrev DegreeTwoCyclicArchiveRebind.Hosts := boundHostRosterBits
abbrev DegreeTwoCyclicArchiveRebind.Storage := hostOccurrenceStorageBits
abbrev State_degreeTwoCyclicArchiveRebind := boundHostStateBits
abbrev DegreeTwoCyclicArchiveRebind.Binding := hostPassageBindingBits
abbrev DegreeTwoCyclicArchiveRebind.Numbers := listBitEncoding N_degreeTwoCyclicArchiveRebind
abbrev Edit_degreeTwoCyclicArchiveRebind := prodBitEncoding N_degreeTwoCyclicArchiveRebind (prodBitEncoding Binding Numbers)

/-- The input of the archive rebinding. -/
abbrev DegreeTwoCyclicArchiveRebindInput := BoundHostState × (ℕ × HostPassageBinding × List ℕ)

/-- Allocate the middle passage and keep the exterior's original
passage slots in their emitted reference order. -/
def degreeTwoCyclicArchiveRebindProgram :
    Program DegreeTwoCyclicArchiveRebindInput BoundHostState (prodBitEncoding State_degreeTwoCyclicArchiveRebind Edit_degreeTwoCyclicArchiveRebind) State_degreeTwoCyclicArchiveRebind :=
  let state := projectFirst State_degreeTwoCyclicArchiveRebind Edit_degreeTwoCyclicArchiveRebind
  let edit := projectSecond State_degreeTwoCyclicArchiveRebind Edit_degreeTwoCyclicArchiveRebind
  let storage := (projectFirst Storage Hosts).comp state
  let rows := (projectSecond Storage Hosts).comp state
  let atHost := (projectFirst N_degreeTwoCyclicArchiveRebind (prodBitEncoding Binding Numbers)).comp edit
  let data := (projectSecond N_degreeTwoCyclicArchiveRebind (prodBitEncoding Binding Numbers)).comp edit
  let binding := (projectFirst Binding Numbers).comp data
  let old := (selectFramedListGetD Slots []).comp (atHost.fanout rows)
  let retained := boundHostRetainedPassagesProgram.comp
    (storage.fanout (old.fanout ((projectSecond Binding Numbers).comp data)))
  let nextNumber := ((lengthFramedList Binding).comp
    (projectSecond rootFringeDirectoryBits (listBitEncoding Binding))).comp storage
  let passage := ((sumInr checkerboardSocketPairBits (sumBitEncoding N_degreeTwoCyclicArchiveRebind N_degreeTwoCyclicArchiveRebind)).comp (sumInr N_degreeTwoCyclicArchiveRebind N_degreeTwoCyclicArchiveRebind)).comp nextNumber
  let next := (consFramedList Slot).comp (passage.fanout retained)
  (appendHostPassageBindingProgram.comp (storage.fanout binding)).fanout
    ((setFramedList Slots).comp ((atHost.fanout next).fanout rows))

end SymPlGH.Record
