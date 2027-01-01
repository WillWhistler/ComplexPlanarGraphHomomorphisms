module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Flat-row-append input preparation

This module proves the complete representation-level preparation pass for
the flat-row append client.  It first restores the reversed second row onto
the selected client stack, then prefixes a framed copy of the retained first
row while restoring that retained row exactly.

The generic word theorem exposes the bit-level cost.  Its canonical
specialisation identifies the resulting stack family with the genuine
`rowAppendEntry` used by the imported client theorem.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing
open SymPlGH.Complexity.TM2Run

noncomputable section

/-- Equality on `inner.K` is decidable. -/
local instance rowAppendPrepareInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Exact preparation passes -/

set_option backward.proofsInPublic true in
/-- Restore a reversed second-row word onto the selected row-append input
stack. -/
def moveRowAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (stored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.appendRow field)))
        outerState
        { contents with fieldReverse := stored }
        inner.initialState
        (rowAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.beginSimplePrefix
              (.appendRow field)))
          { buffer := none,
            action := .appendRow field }
          { contents with fieldReverse := [] }
          inner.initialState
          (rowAppendInitInnerStacks
            (stored.reverse ++ accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      accumulated with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_moveRowAppend_nil
            contents outerState field
            inner.initialState
            (rowAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_moveRowAppend_cons
            contents outerState field bit stored
            inner.initialState
            (rowAppendInitInnerStacks accumulated)
            (rowAppendInputSymbols accumulated))
      rw [rowAppendInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [rowAppendInitInnerStacks_push
        bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          (by simpa using firstStep)
          (by
            simpa [List.reverse_cons,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

/-- Push the product separator above the restored second-row word. -/
def beginRowAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.beginSimplePrefix
            (.appendRow field)))
        outerState contents inner.initialState
        (rowAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.buildSimplePrefix
              (.appendRow field)))
          outerState contents inner.initialState
          (rowAppendInitInnerStacks
            (true :: accumulated))))
      1 := by
  have step :=
    evalsToInTimeOne machine.step
      (step_beginRowAppendPrefix
        contents outerState field
        inner.initialState
        (rowAppendInitInnerStacks accumulated)
        (rowAppendInputSymbols accumulated))
  rw [rowAppendInitInnerStacks_update
    accumulated accumulated] at step
  rw [rowAppendInitInnerStacks_push
    true accumulated] at step
  exact step

set_option backward.proofsInPublic true in
/-- Copy a retained reversed first-row word into its framed product prefix,
while retaining a restoration copy. -/
def buildRowAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (stored scratch accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.buildSimplePrefix
            (.appendRow field)))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              (.row field) stored
          retainScratch := scratch }
        inner.initialState
        (rowAppendInitInnerStacks accumulated))
      (some
        (cfg
          (.inl
            (.restoreSimplePrefix
              (.appendRow field)))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) []
            retainScratch :=
              stored.reverse ++ scratch }
          inner.initialState
          (rowAppendInitInnerStacks
            (framedListPayload stored.reverse ++
              accumulated))))
      (stored.length + 1) := by
  induction stored generalizing outerState
      scratch accumulated with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_buildRowAppendPrefix_nil
            contents outerState field scratch
            inner.initialState
            (rowAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_buildRowAppendPrefix_cons
            contents outerState field bit stored
            scratch inner.initialState
            (rowAppendInitInnerStacks accumulated)
            (rowAppendInputSymbols accumulated))
      rw [rowAppendInitInnerStacks_update
        accumulated accumulated] at firstStep
      rw [rowAppendInitInnerStacks_push_two
        false bit accumulated] at firstStep
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: scratch)
          (false :: bit :: accumulated)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _
          (by simpa using firstStep)
          (by
            simpa [List.reverse_cons,
              framedListPayload_append,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

set_option backward.proofsInPublic true in
/-- Restore the retained first-row word and enter the row-append client's
genuine main label. -/
def restoreRowAppendPrefix_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (stored restored accumulated : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.restoreSimplePrefix
            (.appendRow field)))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              (.row field) restored
          retainScratch := stored }
        inner.initialState
        (rowAppendInitInnerStacks accumulated))
      (some
        (cfg (.inr rowAppendMainLabel)
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field)
                (stored.reverse ++ restored)
            retainScratch := [] }
          inner.initialState
          (rowAppendInitInnerStacks accumulated)))
      (stored.length + 1) := by
  induction stored generalizing outerState
      restored with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_restoreRowAppendPrefix_nil
            { contents with
              firstList :=
                Function.update contents.firstList
                  (.row field) restored }
            outerState field inner.initialState
            (rowAppendInitInnerStacks
              accumulated)))
  | cons bit stored induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_restoreRowAppendPrefix_cons
            contents outerState field bit stored
            restored inner.initialState
            (rowAppendInitInnerStacks
              accumulated))
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: restored)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (stored.length + 1)
          _ _ _ firstStep
          (by
            simpa [List.reverse_cons,
              List.append_assoc] using tailRun)
      simpa [Nat.add_assoc] using complete

/-! ## Complete preparation boundary -/

set_option backward.proofsInPublic true in
/-- Prepare arbitrary already-encoded row words for the flat append client.
The cost is stated directly in physical input bits. -/
def prepareRowAppendWords_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (firstWord secondWord : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.appendRow field)))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              (.row field) firstWord.reverse
          retainScratch := []
          fieldReverse := secondWord.reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr rowAppendMainLabel)
          { buffer := none,
            action := .appendRow field }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field) firstWord.reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (rowAppendInitInnerStacks
            (productFirstFrame firstWord ++
              secondWord))))
      (secondWord.length +
        2 * firstWord.length + 4) := by
  have move :=
    moveRowAppend_evalsInTime
      { contents with
        firstList :=
          Function.update contents.firstList
            (.row field) firstWord.reverse
        retainScratch := [] }
      outerState field secondWord.reverse []
  have delimiter :=
    beginRowAppendPrefix_evalsInTime
      { contents with
        firstList :=
          Function.update contents.firstList
            (.row field) firstWord.reverse
        retainScratch := []
        fieldReverse := [] }
      { buffer := none,
        action := .appendRow field }
      field secondWord
  have build :=
    buildRowAppendPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none,
        action := .appendRow field }
      field firstWord.reverse []
      (true :: secondWord)
  have restore :=
    restoreRowAppendPrefix_evalsInTime
      { contents with fieldReverse := [] }
      { buffer := none,
        action := .appendRow field }
      field firstWord []
      (framedListPayload firstWord ++
        true :: secondWord)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step (secondWord.reverse.length + 1) 1
      _ _ _
      (by simpa using move)
      (by simpa using delimiter)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((secondWord.reverse.length + 1) + 1)
      (firstWord.reverse.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by simpa using build)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((secondWord.reverse.length + 1) + 1 +
        (firstWord.reverse.length + 1))
      (firstWord.length + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [
          TM2RetainedWordRow.productFirstFrame_eq_payload_append,
          List.append_assoc] using restore)
  convert complete using 1
  all_goals simp [
    TM2RetainedWordRow.productFirstFrame_eq_payload_append,
    List.append_assoc]
  omega

/-- Prepare two semantic rows for the genuine flat-row-append client
entry.  The retained first row is restored byte-for-byte. -/
def prepareRowAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (field : RowField)
    (first second : List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl (.moveField (.appendRow field)))
        outerState
        { contents with
          firstList :=
            Function.update contents.firstList
              (.row field)
              (RecordWords.rowEncoding.encode first).reverse
          retainScratch := []
          fieldReverse :=
            (RecordWords.rowEncoding.encode second).reverse }
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inr rowAppendMainLabel)
          { buffer := none,
            action := .appendRow field }
          { contents with
            firstList :=
              Function.update contents.firstList
                (.row field)
                (RecordWords.rowEncoding.encode first).reverse
            retainScratch := []
            fieldReverse := [] }
          inner.initialState
          (rowAppendEntry (first, second)).stk))
      ((RecordWords.rowEncoding.encode second).length +
        2 * (RecordWords.rowEncoding.encode first).length +
        4) := by
  simpa [rowAppendEntry_stk,
    rowAppendInputBits_pair] using
    (prepareRowAppendWords_evalsInTime
      contents outerState field
      (RecordWords.rowEncoding.encode first)
      (RecordWords.rowEncoding.encode second))

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
