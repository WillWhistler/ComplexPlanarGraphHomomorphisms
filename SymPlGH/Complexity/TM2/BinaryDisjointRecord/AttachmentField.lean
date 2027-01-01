module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.SecondRow
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.AttachmentShiftField
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.RowAppendField

/-!
# Complete attachment-row field for disjoint union

This module closes the most structurally involved fixed row: canonical
parsing, nested two-offset shift, intermediate collection, flat append to
the retained first attachment row, and canonical output framing.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- The step count of the attachment-row field. -/
def attachmentFieldTime
    (first second : RecordWords) : ℕ :=
  (RecordWords.rowEncoding.size second.attach + 1) +
    attachmentShiftRoundTripTime
      first.vertexCount first.boundaryCount
      second.attach +
    rowAppendRoundTripTime
      first.attach
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((first.vertexCount,
            first.boundaryCount),
          second.attach))

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `attachmentField` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def attachmentField_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (remaining outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readSecondRow .attach))
        outerState
        (FirstStorage.contents base first
          (RecordWords.fieldFrame second.attach ++
            remaining)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (.readSecondRow .pairing))
          initialOuterState
          (FirstStorage.contents base first
            remaining []
            ((RecordWords.fieldFrame
                (first.attach ++
                  TM2BinaryAttachmentShiftRow.shiftRowWords
                    ((first.vertexCount,
                        first.boundaryCount),
                      second.attach))).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (attachmentFieldTime first second) := by
  have parse :=
    secondCanonicalRow_evalsInTime
      (FirstStorage.contents base first
        remaining [] outputReverse)
      outerState .attach second.attach
      remaining [] inner.initialState
      emptyInnerStacks
  have shift :=
    attachmentShiftRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      { outerState with buffer := some false }
      first.vertexCount first.boundaryCount
      second.attach remaining outputReverse
  simp only [
    attachmentShiftFieldContents_firstStorage] at shift
  have append :=
    rowAppendRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState .attach
      (FirstStorage.row first .attach)
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((first.vertexCount,
            first.boundaryCount),
          second.attach))
      remaining outputReverse
  simp only [
    rowAppendFieldContents_firstStorage] at append
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (RecordWords.rowEncoding.size
        second.attach + 1)
      (attachmentShiftRoundTripTime
        first.vertexCount first.boundaryCount
        second.attach)
      _ _ _
      (by simpa using parse)
      (by
        simpa [afterSecondRowRead,
          FirstStorage.contents] using shift)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          second.attach + 1) +
        attachmentShiftRoundTripTime
          first.vertexCount first.boundaryCount
          second.attach)
      (rowAppendRoundTripTime
        first.attach
        (TM2BinaryAttachmentShiftRow.shiftRowWords
          ((first.vertexCount,
              first.boundaryCount),
            second.attach)))
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [FirstStorage.contents,
          FirstStorage.row] using append)
  simpa [attachmentFieldTime, afterRowAppend,
    FirstStorage.contents, FirstStorage.row,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
