module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.FirstStorage
public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.ScalarField

/-!
# Four-scalar sequence for disjoint union

This module invokes the complete scalar-field pipeline four times in record
order.  Its endpoint is the first row field, with the four canonical sum
frames accumulated literally and the complete retained-first-record
invariant unchanged.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Raw sum word selected by one scalar-field index. -/
def scalarSumWord
    (first second : RecordWords)
    (field : ScalarField) : List Bool :=
  TM2BinaryAddition.sumWords false
    (FirstStorage.scalarWord first field,
      FirstStorage.scalarWord second field)

/-- Canonical output frame selected by one scalar-field index. -/
def scalarSumFrame
    (first second : RecordWords)
    (field : ScalarField) : List Bool :=
  RecordWords.fieldFrame
    [scalarSumWord first second field]

/-- The four scalar output frames in physical record order. -/
def scalarSumPrefix
    (first second : RecordWords) : List Bool :=
  scalarSumFrame first second .flag_count ++
    scalarSumFrame first second .vertexCount ++
    scalarSumFrame first second .boundaryCount ++
    scalarSumFrame first second .circles

/-- Exact sum of the four independently audited field budgets. -/
def scalarSequenceTime
    (first second : RecordWords) : ℕ :=
  scalarFieldTime first.flag_count second.flag_count +
    scalarFieldTime first.vertexCount second.vertexCount +
    scalarFieldTime
      first.boundaryCount second.boundaryCount +
    scalarFieldTime first.circles second.circles

/-- Specialising the generic scalar boundary contents to the selected word
of a canonically retained first record recovers the central storage
invariant exactly. -/
@[simp]
theorem scalarFieldContents_firstStorage
    (base : OuterContents)
    (first : RecordWords)
    (field : ScalarField)
    (input fieldReverse outputReverse : List Bool) :
    scalarFieldContents
        (FirstStorage.contents base first [] [] [])
        field
        (FirstStorage.scalarWord first field)
        input fieldReverse outputReverse =
      FirstStorage.contents base first
        input fieldReverse outputReverse := by
  unfold scalarFieldContents FirstStorage.contents
  rw [FirstStorage.scalarStacks_update]

set_option backward.proofsInPublic true in
/-- Process all four second-record scalar fields. -/
def scalarSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords)
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readSecondScalar
            .flag_count .token))
        outerState
        (FirstStorage.contents base first
          (RecordWords.componentWord second)
          [] outputReverse)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (.readSecondRow .attach))
          initialOuterState
          (FirstStorage.contents base first
            (FirstStorage.rowTableSuffix second)
            []
            ((scalarSumPrefix first second).reverse
              ++ outputReverse))
          inner.initialState emptyInnerStacks))
      (scalarSequenceTime first second) := by
  have flag :=
    scalarField_evalsInTime
      (FirstStorage.contents base first [] [] [])
      outerState .flag_count
      (FirstStorage.scalarWord first .flag_count)
      (FirstStorage.scalarWord second .flag_count)
      (RecordWords.fieldFrame [second.vertexCount] ++
        RecordWords.fieldFrame [second.boundaryCount] ++
        RecordWords.fieldFrame [second.circles] ++
        FirstStorage.rowTableSuffix second)
      outputReverse
  have vertex :=
    scalarField_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState .vertexCount
      (FirstStorage.scalarWord first .vertexCount)
      (FirstStorage.scalarWord second .vertexCount)
      (RecordWords.fieldFrame [second.boundaryCount] ++
        RecordWords.fieldFrame [second.circles] ++
        FirstStorage.rowTableSuffix second)
      ((scalarSumFrame first second .flag_count).reverse ++
        outputReverse)
  have boundary :=
    scalarField_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState .boundaryCount
      (FirstStorage.scalarWord first .boundaryCount)
      (FirstStorage.scalarWord second .boundaryCount)
      (RecordWords.fieldFrame [second.circles] ++
        FirstStorage.rowTableSuffix second)
      ((scalarSumFrame first second .vertexCount).reverse ++
        (scalarSumFrame first second .flag_count).reverse ++
          outputReverse)
  have circles :=
    scalarField_evalsInTime
      (FirstStorage.contents base first [] [] [])
      initialOuterState .circles
      (FirstStorage.scalarWord first .circles)
      (FirstStorage.scalarWord second .circles)
      (FirstStorage.rowTableSuffix second)
      ((scalarSumFrame first second .boundaryCount).reverse ++
        (scalarSumFrame first second .vertexCount).reverse ++
          (scalarSumFrame first second .flag_count).reverse ++
            outputReverse)
  simp only [scalarFieldContents_firstStorage] at flag vertex boundary circles
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (scalarFieldTime
        first.flag_count second.flag_count)
      (scalarFieldTime
        first.vertexCount second.vertexCount)
      _ _ _
      (by
        simpa [FirstStorage.componentWord_eq_scalarPrefix_append,
          FirstStorage.scalarPrefix,
          scalarFieldContents_firstStorage,
          afterScalarCollect,
          scalarSumFrame, scalarSumWord,
          FirstStorage.scalarWord,
          List.append_assoc] using flag)
      (by
        simpa [scalarFieldContents_firstStorage,
          afterScalarCollect,
          scalarSumFrame, scalarSumWord,
          FirstStorage.scalarWord,
          List.append_assoc] using vertex)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (scalarFieldTime
          first.flag_count second.flag_count +
        scalarFieldTime
          first.vertexCount second.vertexCount)
      (scalarFieldTime
        first.boundaryCount second.boundaryCount)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [scalarFieldContents_firstStorage,
          afterScalarCollect,
          scalarSumFrame, scalarSumWord,
          FirstStorage.scalarWord,
          List.append_assoc] using boundary)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (scalarFieldTime
          first.flag_count second.flag_count +
        scalarFieldTime
          first.vertexCount second.vertexCount +
        scalarFieldTime
          first.boundaryCount second.boundaryCount)
      (scalarFieldTime
        first.circles second.circles)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [scalarFieldContents_firstStorage,
          afterScalarCollect,
          scalarSumFrame, scalarSumWord,
          FirstStorage.scalarWord,
          List.append_assoc] using circles)
  simpa [scalarFieldContents_firstStorage,
    FirstStorage.componentWord_eq_scalarPrefix_append,
    FirstStorage.scalarPrefix,
    scalarSequenceTime, scalarSumPrefix,
    scalarSumFrame, scalarSumWord,
    FirstStorage.scalarWord,
    List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
