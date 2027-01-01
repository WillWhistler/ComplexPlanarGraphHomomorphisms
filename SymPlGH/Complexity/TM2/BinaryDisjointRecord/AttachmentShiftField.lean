module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.AttachmentCollect
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete attachment-shift round trip

This module composes the nested-product preparation, independently verified
attachment-row shift client, and intermediate result collection.  It stops
at the flat attachment-row append action.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- The stack contents during the attachment-shift field. -/
def attachmentShiftFieldContents
    (contents : OuterContents)
    (vertex boundary : List Bool)
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstScalar :=
      Function.update
        (Function.update contents.firstScalar
          .vertexCount vertex.reverse)
        .boundaryCount boundary.reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-- The attachment-shift field contents built from the first-record storage are that storage with
    the given input, field and output stacks. -/
@[simp]
theorem attachmentShiftFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    attachmentShiftFieldContents
        (FirstStorage.contents base first [] [] [])
        first.vertexCount first.boundaryCount
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold attachmentShiftFieldContents
    FirstStorage.contents
  change
    { base with
        input := input
        firstComponentReverse := []
        firstComponent := []
        firstScalar :=
          Function.update
            (Function.update
              (FirstStorage.scalarStacks first)
              .vertexCount
              (FirstStorage.scalarWord
                first .vertexCount).reverse)
            .boundaryCount
            (FirstStorage.scalarWord
              first .boundaryCount).reverse
        firstList := FirstStorage.listStacks first
        retainScratch := []
        fieldReverse := fieldReverse
        outputReverse := outputReverse } =
      _
  rw [FirstStorage.scalarStacks_update,
    FirstStorage.scalarStacks_update]

/-- The step count of the attachment-shift round trip. -/
def attachmentShiftRoundTripTime
    (vertex boundary : List Bool)
    (row : List (List Bool)) : ℕ :=
  ((RecordWords.rowEncoding.encode row).length +
    2 * boundary.length +
    2 * vertex.length + 6) +
    (attachmentShiftWitness.time.eval
      (attachmentShiftInputBits
        ((vertex, boundary), row)).length + 2) +
    ((RecordWords.rowEncoding.encode
      (TM2BinaryAttachmentShiftRow.shiftRowWords
        ((vertex, boundary), row))).length + 2)

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `attachmentShiftRoundTrip` phase from the given
    configuration: the configuration it reaches and a bound on the number of steps. -/
def attachmentShiftRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (vertex boundary : List Bool)
    (row : List (List Bool))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField .shiftAttachment))
        outerState
        (attachmentShiftFieldContents contents
          vertex boundary input
          (RecordWords.rowEncoding.encode row).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.moveField
              (.appendRow .attach)))
          initialOuterState
          (attachmentShiftFieldContents contents
            vertex boundary input
            (RecordWords.rowEncoding.encode
              (TM2BinaryAttachmentShiftRow.shiftRowWords
                ((vertex, boundary), row))).reverse
            outputReverse)
          inner.initialState emptyInnerStacks))
      (attachmentShiftRoundTripTime
        vertex boundary row) := by
  have prepare :=
    prepareAttachmentShift_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState vertex boundary row
  have call :=
    attachmentShiftCall_evalsInTime
      { buffer := none,
        action := .shiftAttachment }
      (attachmentShiftFieldContents contents
        vertex boundary input [] outputReverse)
      ((vertex, boundary), row)
  have collect :=
    dispatchCollectAttachmentShift_evalsInTime
      (attachmentShiftFieldContents contents
        vertex boundary input [] outputReverse)
      { buffer := none,
        action := .shiftAttachment }
      (attachmentShiftReturned
        ((vertex, boundary), row)).var
      vertex boundary row []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.encode row).length +
        2 * boundary.length +
        2 * vertex.length + 6)
      (attachmentShiftWitness.time.eval
        (attachmentShiftInputBits
          ((vertex, boundary), row)).length + 2)
      _ _ _
      (by
        simpa [attachmentShiftFieldContents] using
          prepare)
      (by
        simpa [attachmentShiftFieldContents] using
          call)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((RecordWords.rowEncoding.encode row).length +
          2 * boundary.length +
          2 * vertex.length + 6) +
        (attachmentShiftWitness.time.eval
          (attachmentShiftInputBits
            ((vertex, boundary), row)).length + 2))
      ((RecordWords.rowEncoding.encode
        (TM2BinaryAttachmentShiftRow.shiftRowWords
          ((vertex, boundary), row))).length + 2)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [attachmentShiftFieldContents] using
          collect)
  simpa [attachmentShiftRoundTripTime,
    attachmentShiftFieldContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
