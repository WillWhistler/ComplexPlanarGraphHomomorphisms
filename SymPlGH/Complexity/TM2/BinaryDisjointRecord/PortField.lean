module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.SecondRow
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.TableOffsetField
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.TableAppendField

/-!
# Complete port-table pipeline for disjoint union

This module consumes the untouched second port tail, applies the retained
first flag offset through the nested table client, appends the retained
first table, and copies the complete resulting record tail directly into
the reverse public output accumulator.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- The port table of the union: the first table followed by the offset second table. -/
def portOutputTable
    (first second : RecordWords) :
    List (List (List Bool)) :=
  first.portFlag ++
    TM2BinaryAdditionTable.addOffsetTableWords
      (first.flag_count, second.portFlag)

/-- The encoded port table of the union. -/
def portOutputTail
    (first second : RecordWords) : List Bool :=
  (listBitEncoding RecordWords.rowEncoding).encode
    (portOutputTable first second)

/-- The step count of the port field. -/
def portFieldTime
    (first second : RecordWords) : ℕ :=
  (RecordWords.tailEncoding second).length + 1 +
    tableOffsetRoundTripTime
      first.flag_count second.portFlag +
    tableAppendRoundTripTime
      first.portFlag
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flag_count, second.portFlag))

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `portField` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def portField_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readSecondPort)
        outerState
        (FirstStorage.contents base first
          (RecordWords.tailEncoding second)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flag_count))
          initialOuterState
          (FirstStorage.contents base first
            [] []
            ((portOutputTail
                first second).reverse ++
              outputReverse))
          inner.initialState emptyInnerStacks))
      (portFieldTime first second) := by
  have parse :=
    secondPort_evalsInTime
      (FirstStorage.contents base first
        [] [] outputReverse)
      outerState
      (RecordWords.tailEncoding second) []
      inner.initialState emptyInnerStacks
  have offset :=
    tableOffsetRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      { outerState with buffer := none }
      first.flag_count second.portFlag
      [] outputReverse
  simp only [
    tableOffsetFieldContents_firstStorage] at offset
  have append :=
    tableAppendRoundTrip_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState first.portFlag
      (TM2BinaryAdditionTable.addOffsetTableWords
        (first.flag_count, second.portFlag))
      [] outputReverse
  simp only [
    tableAppendFieldContents_firstStorage] at append
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.tailEncoding second).length + 1)
      (tableOffsetRoundTripTime
        first.flag_count second.portFlag)
      _ _ _
      (by
        simpa [FirstStorage.contents] using parse)
      (by
        simpa [RecordWords.tailEncoding,
          FirstStorage.contents] using offset)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (((RecordWords.tailEncoding second).length + 1) +
        tableOffsetRoundTripTime
          first.flag_count second.portFlag)
      (tableAppendRoundTripTime
        first.portFlag
        (TM2BinaryAdditionTable.addOffsetTableWords
          (first.flag_count, second.portFlag)))
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [portOutputTail, portOutputTable,
          FirstStorage.contents] using append)
  simpa [portFieldTime, portOutputTail,
    portOutputTable, FirstStorage.contents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
