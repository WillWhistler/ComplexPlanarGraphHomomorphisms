module

public import SymPlGH.Problem.RecursiveHostArchive
public import SymPlGH.Problem.Chronological.ChronologicalBlackBigonPorts
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow

/-!
# Open the archived arcs at a printed black bigon

The selected host opens at the first printed corner and splits
at the second. Both ordered arcs can contain the original saved
C slots, alongside the direct fringe occurrences.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.Record.BoundHostSlot

abbrev N_blackBigonArchivedArcs := natBitEncoding
abbrev BlackBigonArchivedArcs.Step := fieldedCheckerboardStepBits
open BlackBigonArchivedArcs
abbrev BlackBigonArchivedArcs.Control := prodBitEncoding Step N_blackBigonArchivedArcs
abbrev BlackBigonArchivedArcs.Slot := boundHostSlotBits
abbrev BlackBigonArchivedArcs.Word := boundHostWordBits
abbrev BlackBigonArchivedArcs.Hosts := boundHostRosterBits
abbrev BlackBigonArchivedArcs.Arcs := prodBitEncoding Word Word

/-- The two printed sockets cut the same old row. The actual
occurrence slots are emitted in their stored circular order. -/
def blackBigonArchivedArcsProgram : Program ((FieldedCheckerboardStep × ℕ) × List (List BoundHostSlot))
    (List BoundHostSlot × List BoundHostSlot) (prodBitEncoding Control Hosts) Arcs := by
  let control := projectFirst Control Hosts
  let host := projectSecond Control Hosts
  let step := (projectFirst Step N_blackBigonArchivedArcs).comp control
  let negative := (projectSecond Step N_blackBigonArchivedArcs).comp control
  let corners := (projectFirst (prodBitEncoding N_blackBigonArchivedArcs N_blackBigonArchivedArcs) (prodBitEncoding N_blackBigonArchivedArcs N_blackBigonArchivedArcs)).comp (blackBigonStepSlotsProgram.comp step)
  let mark (read : Program (ℕ × ℕ) ℕ (prodBitEncoding N_blackBigonArchivedArcs N_blackBigonArchivedArcs) N_blackBigonArchivedArcs) :=
    (sumInl checkerboardSocketPairBits (sumBitEncoding N_blackBigonArchivedArcs N_blackBigonArchivedArcs)).comp
      (checkerboardBlackSocketPairProgram.comp (negative.fanout (read.comp corners)))
  let first := mark (projectFirst N_blackBigonArchivedArcs N_blackBigonArchivedArcs)
  let second := mark (projectSecond N_blackBigonArchivedArcs N_blackBigonArchivedArcs)
  let row := (rootWordContainingPortProgram Slot).comp (first.fanout host)
  let opened := (degreeTwoPhysicalVisitsProgram Slot).comp (row.fanout first)
  let stop := (firstIndexFramedList Slot).comp (second.fanout opened)
  exact ((takeFramedList Slot).comp (stop.fanout opened)).fanout
    ((dropVariableFramedList Slot).comp ((successor.comp stop).fanout opened))

attribute [local irreducible] blackBigonStepSlotsProgram

namespace FieldedCheckerboardCutRead

variable {source : MapCode} {well : source.WellFormed} {step : FieldedCheckerboardStep}
  (C : FieldedCheckerboardCutRead source well step)

end FieldedCheckerboardCutRead

end SymPlGH.Record
