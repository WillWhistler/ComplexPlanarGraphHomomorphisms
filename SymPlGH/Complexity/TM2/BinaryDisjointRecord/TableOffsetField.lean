module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.TableOffsetCollect
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete port-table-offset round trip

This module composes preparation, the independently verified nested table
offset client, and collection of its transformed table for the final append
phase.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- The stack contents during the table-offset field. -/
def tableOffsetFieldContents
    (contents : OuterContents)
    (offset : List Bool)
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { contents with
    input := input
    firstScalar :=
      Function.update contents.firstScalar
        .flag_count offset.reverse
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-- The table-offset field contents built from the first-record storage are that storage with the
    given input, field and output stacks. -/
@[simp]
theorem tableOffsetFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    tableOffsetFieldContents
        (FirstStorage.contents base first [] [] [])
        first.flag_count
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold tableOffsetFieldContents FirstStorage.contents
  change
    { base with
        input := input
        firstComponentReverse := []
        firstComponent := []
        firstScalar :=
          Function.update
            (FirstStorage.scalarStacks first)
            .flag_count
            (FirstStorage.scalarWord
              first .flag_count).reverse
        firstList := FirstStorage.listStacks first
        retainScratch := []
        fieldReverse := fieldReverse
        outputReverse := outputReverse } =
      _
  rw [FirstStorage.scalarStacks_update]

/-- The step count of the table-offset round trip. -/
def tableOffsetRoundTripTime
    (offset : List Bool)
    (table : List (List (List Bool))) : ℕ :=
  (((listBitEncoding
      RecordWords.rowEncoding).encode table).length +
    2 * offset.length + 4) +
    (tableOffsetWitness.time.eval
      (tableOffsetInputBits (offset, table)).length + 1) +
    (((listBitEncoding
      RecordWords.rowEncoding).encode
        (TM2BinaryAdditionTable.addOffsetTableWords
          (offset, table))).length + 2)

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `tableOffsetRoundTrip` phase from the given
    configuration: the configuration it reaches and a bound on the number of steps. -/
def tableOffsetRoundTrip_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (offset : List Bool)
    (table : List (List (List Bool)))
    (input outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.moveField .offsetTable))
        outerState
        (tableOffsetFieldContents contents offset
          input
          ((listBitEncoding
            RecordWords.rowEncoding).encode table).reverse
          outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl (.moveField .appendTable))
          initialOuterState
          (tableOffsetFieldContents contents offset
            input
            ((listBitEncoding
              RecordWords.rowEncoding).encode
                (TM2BinaryAdditionTable.addOffsetTableWords
                  (offset, table))).reverse
            outputReverse)
          inner.initialState emptyInnerStacks))
      (tableOffsetRoundTripTime offset table) := by
  have prepare :=
    prepareTableOffset_evalsInTime
      { contents with
        input := input
        outputReverse := outputReverse }
      outerState offset table
  have call :=
    tableOffsetCall_evalsInTime
      { buffer := none, action := .offsetTable }
      (tableOffsetFieldContents contents offset
        input [] outputReverse)
      (offset, table)
  have collect :=
    dispatchCollectTableOffset_evalsInTime
      (tableOffsetFieldContents contents offset
        input [] outputReverse)
      { buffer := none, action := .offsetTable }
      (tableOffsetReturned (offset, table)).var
      offset table []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((listBitEncoding
          RecordWords.rowEncoding).encode table).length +
        2 * offset.length + 4)
      (tableOffsetWitness.time.eval
        (tableOffsetInputBits
          (offset, table)).length + 1)
      _ _ _
      (by
        simpa [tableOffsetFieldContents] using prepare)
      (by
        simpa [tableOffsetFieldContents] using call)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((((listBitEncoding
          RecordWords.rowEncoding).encode table).length +
          2 * offset.length + 4) +
        (tableOffsetWitness.time.eval
          (tableOffsetInputBits
            (offset, table)).length + 1))
      (((listBitEncoding
        RecordWords.rowEncoding).encode
          (TM2BinaryAdditionTable.addOffsetTableWords
            (offset, table))).length + 2)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [tableOffsetFieldContents] using collect)
  simpa [tableOffsetRoundTripTime,
    tableOffsetFieldContents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
