module

public import SymPlGH.Complexity.TM2.BinaryBoundaryRecord.Finish

/-!
# Complete exact run of raw boundary reversal

This is the semantic composition layer for the fixed-record router.  A
reviewer can read the proof as the record layout itself:

1. copy flag and vertex counts;
2. copy and retain the boundary count;
3. copy circles;
4. transform attachments;
5. copy pairing and arity;
6. reverse the boundary-flag row; and
7. copy the port tail, clear retained storage, and emit.

No polynomial inequalities occur here.  The theorem records the exact sum
of the component costs and identifies the final bitstring exactly.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryBoundaryRecord

open Turing
open SymPlGH.Complexity.TM2Run

noncomputable section

/-- The standard machine entry is the explicit fixed-record configuration
with all private stacks empty. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList machine word =
      cfg (.inl (.copyField .flag_count))
        initialOuterState word [] [] [] [] []
        inner.initialState emptyInnerStacks := by
  unfold Turing.initList cfg recordStacks
    emptyInnerStacks machine initialOuterState
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-- Exact cost of routing the eight fixed fields, stopping immediately
before the arbitrary port-row suffix. -/
def fixedFieldsTime (record : RecordWords) : ℕ :=
  (RecordWords.rowEncoding.size [record.flag_count] + 1) +
    (RecordWords.rowEncoding.size [record.vertexCount] + 1) +
    (2 * record.boundaryCount.length + 5) +
    (RecordWords.rowEncoding.size [record.circles] + 1) +
    attachmentFieldTime record.boundaryCount record.attach +
    (RecordWords.rowEncoding.size record.pairing + 1) +
    (RecordWords.rowEncoding.size record.arity + 1) +
    boundaryFieldTime record.boundaryFlag

/-- Exact cost of the whole public run. -/
def recordTime (record : RecordWords) : ℕ :=
  fixedFieldsTime record +
    ((((listBitEncoding RecordWords.rowEncoding).encode
          record.portFlag).length + 1) +
      (record.boundaryCount.reverse.length + 1) +
      ((((listBitEncoding RecordWords.rowEncoding).encode
              record.portFlag).reverse ++
            (RecordWords.fixedPrefix
              record.reverseBoundary).reverse).length + 1))

/-! ## Eight fixed fields -/

set_option backward.proofsInPublic true in
/-- Route the complete fixed prefix, preserving the literal record order in
the reverse accumulator and stopping at the opaque suffix. -/
def fixedFields_evalsInTime
    (record : RecordWords)
    (tail outputReverse output : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.copyField .flag_count))
        initialOuterState
        (RecordWords.fixedPrefix record ++ tail)
        [] [] [] outputReverse output
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .copyTail)
          initialOuterState tail
          record.boundaryCount.reverse [] []
          ((RecordWords.fixedPrefix
              record.reverseBoundary).reverse ++
            outputReverse)
          output inner.initialState emptyInnerStacks))
      (fixedFieldsTime record) := by
  let f₁ :=
    RecordWords.fieldFrame [record.flag_count]
  let f₂ :=
    RecordWords.fieldFrame [record.vertexCount]
  let f₃ :=
    RecordWords.fieldFrame [record.boundaryCount]
  let f₄ :=
    RecordWords.fieldFrame [record.circles]
  let f₅ :=
    RecordWords.fieldFrame record.attach
  let f₅' :=
    RecordWords.fieldFrame
      (TM2BinaryAttachmentRowMap.reflectAttachmentRowWords
        (record.boundaryCount, record.attach))
  let f₆ :=
    RecordWords.fieldFrame record.pairing
  let f₇ :=
    RecordWords.fieldFrame record.arity
  let f₈ :=
    RecordWords.fieldFrame record.boundaryFlag
  let f₈' :=
    RecordWords.fieldFrame record.boundaryFlag.reverse
  let scannedState : OuterState :=
    { initialOuterState with buffer := some false }
  have flagRun :=
    copyCanonicalField_evalsInTime
      .flag_count initialOuterState
      [record.flag_count]
      (f₂ ++ f₃ ++ f₄ ++ f₅ ++ f₆ ++ f₇ ++ f₈ ++ tail)
      [] [] [] outputReverse output
      inner.initialState emptyInnerStacks
  have vertexRun :=
    copyCanonicalField_evalsInTime
      .vertexCount scannedState
      [record.vertexCount]
      (f₃ ++ f₄ ++ f₅ ++ f₆ ++ f₇ ++ f₈ ++ tail)
      [] [] []
      (f₁.reverse ++ outputReverse) output
      inner.initialState emptyInnerStacks
  have boundaryRun :=
    boundaryField_evalsInTime scannedState
      record.boundaryCount
      (f₄ ++ f₅ ++ f₆ ++ f₇ ++ f₈ ++ tail)
      [] [] []
      ((f₁ ++ f₂).reverse ++ outputReverse)
      output inner.initialState emptyInnerStacks
  have circlesRun :=
    copyCanonicalField_evalsInTime
      .circles scannedState [record.circles]
      (f₅ ++ f₆ ++ f₇ ++ f₈ ++ tail)
      record.boundaryCount.reverse [] []
      ((f₁ ++ f₂ ++ f₃).reverse ++ outputReverse)
      output inner.initialState emptyInnerStacks
  have attachmentRun :=
    attachmentField_evalsInTime scannedState
      record.boundaryCount record.attach
      (f₆ ++ f₇ ++ f₈ ++ tail)
      ((f₁ ++ f₂ ++ f₃ ++ f₄).reverse ++
        outputReverse)
      output
  have pairingRun :=
    copyCanonicalField_evalsInTime
      .pairing initialOuterState record.pairing
      (f₇ ++ f₈ ++ tail)
      record.boundaryCount.reverse [] []
      ((f₁ ++ f₂ ++ f₃ ++ f₄ ++ f₅').reverse ++
        outputReverse)
      output inner.initialState emptyInnerStacks
  have arityRun :=
    copyCanonicalField_evalsInTime
      .arity scannedState record.arity
      (f₈ ++ tail)
      record.boundaryCount.reverse [] []
      ((f₁ ++ f₂ ++ f₃ ++ f₄ ++ f₅' ++ f₆).reverse ++
        outputReverse)
      output inner.initialState emptyInnerStacks
  have boundaryFlagRun :=
    transformBoundaryField_evalsInTime
      scannedState record.boundaryFlag tail
      record.boundaryCount.reverse
      ((f₁ ++ f₂ ++ f₃ ++ f₄ ++ f₅' ++ f₆ ++
          f₇).reverse ++ outputReverse)
      output
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (RecordWords.rowEncoding.size
        [record.flag_count] + 1)
      (RecordWords.rowEncoding.size
        [record.vertexCount] + 1)
      _ _ _
      (by
        simpa [RecordWords.fixedPrefix, f₁, f₂, f₃,
          f₄, f₅, f₆, f₇, f₈, scannedState,
          afterCopy, List.append_assoc] using flagRun)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈,
          scannedState, afterCopy,
          List.append_assoc] using vertexRun)
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1))
      (2 * record.boundaryCount.length + 5)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstTwo)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈,
          scannedState, afterCopy, List.reverse_append,
          List.append_assoc] using boundaryRun)
  have firstFour :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1) +
        (2 * record.boundaryCount.length + 5))
      (RecordWords.rowEncoding.size
        [record.circles] + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstThree)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈,
          scannedState, afterCopy, List.reverse_append,
          List.append_assoc] using circlesRun)
  have firstFive :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1) +
        (2 * record.boundaryCount.length + 5) +
        (RecordWords.rowEncoding.size
          [record.circles] + 1))
      (attachmentFieldTime
        record.boundaryCount record.attach)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstFour)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈,
          scannedState, afterCopy, List.reverse_append,
          List.append_assoc] using attachmentRun)
  have firstSix :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1) +
        (2 * record.boundaryCount.length + 5) +
        (RecordWords.rowEncoding.size
          [record.circles] + 1) +
        attachmentFieldTime
          record.boundaryCount record.attach)
      (RecordWords.rowEncoding.size record.pairing + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstFive)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅', f₆, f₇, f₈,
          afterCopy, List.reverse_append,
          List.append_assoc] using pairingRun)
  have firstSeven :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1) +
        (2 * record.boundaryCount.length + 5) +
        (RecordWords.rowEncoding.size
          [record.circles] + 1) +
        attachmentFieldTime
          record.boundaryCount record.attach +
        (RecordWords.rowEncoding.size record.pairing + 1))
      (RecordWords.rowEncoding.size record.arity + 1)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstSix)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅', f₆, f₇, f₈,
          scannedState, afterCopy, List.reverse_append,
          List.append_assoc] using arityRun)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      ((RecordWords.rowEncoding.size
          [record.flag_count] + 1) +
        (RecordWords.rowEncoding.size
          [record.vertexCount] + 1) +
        (2 * record.boundaryCount.length + 5) +
        (RecordWords.rowEncoding.size
          [record.circles] + 1) +
        attachmentFieldTime
          record.boundaryCount record.attach +
        (RecordWords.rowEncoding.size record.pairing + 1) +
        (RecordWords.rowEncoding.size record.arity + 1))
      (boundaryFieldTime record.boundaryFlag)
      _ _ _
      (by
        simpa [Nat.add_comm, Nat.add_left_comm,
          Nat.add_assoc] using firstSeven)
      (by
        simpa [f₁, f₂, f₃, f₄, f₅', f₆, f₇, f₈,
          scannedState, afterCopy, List.reverse_append,
          List.append_assoc] using boundaryFlagRun)
  simpa [fixedFieldsTime,
    RecordWords.fixedPrefix,
    RecordWords.reverseBoundary_fixedPrefix,
    f₁, f₂, f₃, f₄, f₅', f₆, f₇, f₈',
    List.reverse_append, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Public exact run -/

set_option backward.proofsInPublic true in
/-- The fixed-record machine computes raw boundary reversal exactly from the
standard input configuration to the standard halted output configuration. -/
def reverseBoundary_evalsInTime
    (record : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (RecordWords.bitEncoding.encode record))
      (some
        (Turing.haltList machine
          (RecordWords.bitEncoding.encode
            record.reverseBoundary)))
      (recordTime record) := by
  let tail :=
    (listBitEncoding RecordWords.rowEncoding).encode
      record.portFlag
  rw [initList_eq_cfg,
    RecordWords.bitEncoding_encode_eq_fixedPrefix_append_tail]
  have fixed :=
    fixedFields_evalsInTime record tail [] []
  have finished :=
    finish_evalsInTime initialOuterState
      tail record.boundaryCount.reverse
      (RecordWords.fixedPrefix
        record.reverseBoundary).reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step
      (fixedFieldsTime record)
      ((tail.length + 1) +
        (record.boundaryCount.reverse.length + 1) +
        ((tail.reverse ++
          (RecordWords.fixedPrefix
            record.reverseBoundary).reverse).length + 1))
      _ _ _ fixed (by simpa using finished)
  rw [RecordWords.reverseBoundary_encode_eq_fixedPrefix_append_tail]
  simpa [recordTime, tail, List.append_assoc,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

end

end SymPlGH.Complexity.TM2BinaryBoundaryRecord
