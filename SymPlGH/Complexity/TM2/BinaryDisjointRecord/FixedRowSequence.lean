module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.AttachmentField
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.OffsetRowField
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.ArityField

/-!
# Four fixed-row sequence for disjoint union

This module composes the complete attachment, pairing, arity, and
boundary-flag pipelines in record order.  Its endpoint is the untouched
second port-table tail, with all four canonical row fields accumulated
literally and the retained-first invariant unchanged.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- The attachment row of the union: the first row followed by the shifted second row. -/
def attachmentOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.attach ++
    TM2BinaryAttachmentShiftRow.shiftRowWords
      ((first.vertexCount, first.boundaryCount),
        second.attach)

/-- The pairing row of the union: the first row followed by the offset second row. -/
def pairingOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.pairing ++
    TM2BinaryAdditionRow.addOffsetWords
      (first.flag_count, second.pairing)

/-- The arity row of the union: the concatenation of the two rows. -/
def arityOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.arity ++ second.arity

/-- The boundary-flag row of the union: the first row followed by the offset second row. -/
def boundaryFlagOutputRow
    (first second : RecordWords) :
    List (List Bool) :=
  first.boundaryFlag ++
    TM2BinaryAdditionRow.addOffsetWords
      (first.flag_count, second.boundaryFlag)

/-- The encoded four fixed rows of the union. -/
def fixedRowOutputPrefix
    (first second : RecordWords) : List Bool :=
  RecordWords.fieldFrame
      (attachmentOutputRow first second) ++
    RecordWords.fieldFrame
      (pairingOutputRow first second) ++
    RecordWords.fieldFrame
      (arityOutputRow first second) ++
    RecordWords.fieldFrame
      (boundaryFlagOutputRow first second)

/-- The step count of the four fixed-row fields. -/
def fixedRowSequenceTime
    (first second : RecordWords) : ℕ :=
  attachmentFieldTime first second +
    offsetRowFieldTime first second .pairing +
    arityFieldTime first second +
    offsetRowFieldTime first second .boundaryFlag

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `fixedRowSequence` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def fixedRowSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readSecondRow .attach))
        outerState
        (FirstStorage.contents base first
          (FirstStorage.rowTableSuffix second)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .readSecondPort)
          initialOuterState
          (FirstStorage.contents base first
            (RecordWords.tailEncoding second)
            []
            ((fixedRowOutputPrefix
                first second).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (fixedRowSequenceTime first second) := by
  have attachment :=
    attachmentField_evalsInTime
      base outerState first second
      (RecordWords.fieldFrame second.pairing ++
        RecordWords.fieldFrame second.arity ++
        RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      outputReverse
  have pairing :=
    offsetRowField_evalsInTime
      base initialOuterState first second
      .pairing
      (RecordWords.fieldFrame second.arity ++
        RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (attachmentOutputRow
            first second)).reverse ++
        outputReverse)
  have arity :=
    arityField_evalsInTime
      base initialOuterState first second
      (RecordWords.fieldFrame second.boundaryFlag ++
        RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (pairingOutputRow
            first second)).reverse ++
        (RecordWords.fieldFrame
          (attachmentOutputRow
            first second)).reverse ++
          outputReverse)
  have boundary :=
    offsetRowField_evalsInTime
      base initialOuterState first second
      .boundaryFlag
      (RecordWords.tailEncoding second)
      ((RecordWords.fieldFrame
          (arityOutputRow
            first second)).reverse ++
        (RecordWords.fieldFrame
          (pairingOutputRow
            first second)).reverse ++
          (RecordWords.fieldFrame
            (attachmentOutputRow
              first second)).reverse ++
            outputReverse)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (attachmentFieldTime first second)
      (offsetRowFieldTime first second .pairing)
      _ _ _
      (by
        simpa [FirstStorage.rowTableSuffix,
          attachmentOutputRow,
          List.append_assoc] using attachment)
      (by
        simpa [offsetRowTarget,
          afterRowAppend,
          pairingOutputRow, attachmentOutputRow,
          FirstStorage.row,
          List.append_assoc] using pairing)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (attachmentFieldTime first second +
        offsetRowFieldTime first second .pairing)
      (arityFieldTime first second)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [arityOutputRow,
          pairingOutputRow, attachmentOutputRow,
          List.append_assoc] using arity)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (attachmentFieldTime first second +
        offsetRowFieldTime first second .pairing +
        arityFieldTime first second)
      (offsetRowFieldTime
        first second .boundaryFlag)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [offsetRowTarget,
          afterRowAppend,
          boundaryFlagOutputRow,
          arityOutputRow, pairingOutputRow,
          attachmentOutputRow,
          FirstStorage.row,
          List.append_assoc] using boundary)
  simpa [fixedRowSequenceTime,
    fixedRowOutputPrefix,
    FirstStorage.rowTableSuffix,
    attachmentOutputRow, pairingOutputRow,
    arityOutputRow, boundaryFlagOutputRow,
    List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
