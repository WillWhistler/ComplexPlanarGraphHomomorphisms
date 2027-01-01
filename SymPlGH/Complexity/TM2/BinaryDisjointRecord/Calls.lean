module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.TableClientStacks

/-!
# Imported client runs inside the disjoint-union router

This module is the call/return audit boundary for the balanced six-client
tree. It builds each selected leaf's exact nested entry and returned
configuration, transports the client's bounded run through the
alternative tree, and finally lifts that run into the record host.

No transition of an imported client is unfolded here.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Equality on `inner.K` is decidable. -/
local instance callsInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Common return bridge -/

/-- Any halted six-client configuration is exposed at the caller's single
return label with its state and stacks unchanged. -/
theorem returnCfg_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (configuration :
      Turing.TM2.Cfg inner.Γ inner.Λ inner.σ)
    (halted : configuration.l = none) :
    cfg (.inl .returnDispatch)
        outerState contents
        configuration.var configuration.stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        configuration := by
  unfold cfg TM2Subroutine.liftCfg
  rw [recordStacks_eq_liftStacks]
  simp [halted]
  rfl

/-! ## Scalar-addition leaf -/

/-- External input bits of one raw scalar-addition call. -/
def scalarInputBits
    (words : List Bool × List Bool) :
    List Bool :=
  (prodBitEncoding
    bitstringEncoding bitstringEncoding).encode words

/-- The scalar client input of a pair is the framed first word followed by the second word. -/
@[simp]
theorem scalarInputBits_pair
    (first second : List Bool) :
    scalarInputBits (first, second) =
      productFirstFrame first ++ second := by
  rfl

/-- Internal input word of the scalar-addition leaf. -/
def scalarInputWord
    (words : List Bool × List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₀) :=
  (scalarInputBits words).map
    scalarAux.inputAlphabet.invFun

/-- External result bits of one raw scalar-addition call. -/
def scalarResultBits
    (words : List Bool × List Bool) :
    List Bool :=
  bitstringEncoding.encode
    (TM2BinaryAddition.sumWords false words)

/-- The scalar client result is the binary sum of the two words. -/
@[simp]
theorem scalarResultBits_pair
    (first second : List Bool) :
    scalarResultBits (first, second) =
      TM2BinaryAddition.sumWords false
        (first, second) := by
  rfl

/-- Internal output word of the scalar-addition leaf. -/
def scalarResultWord
    (words : List Bool × List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₁) :=
  (scalarResultBits words).map
    scalarAux.outputAlphabet.invFun

/-- Scalar-leaf initial configuration nested through all three alternative
levels. -/
def scalarEntry
    (words : List Bool × List Bool) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstCfg
        scalarAux attachmentShiftAux
        (Turing.initList scalarAux.tm
          (scalarInputWord words))))

/-- The nested scalar entry has exactly the standard selected-leaf stack
family for its external input bits. -/
@[simp]
theorem scalarEntry_stk
    (words : List Bool × List Bool) :
    (scalarEntry words).stk =
      scalarInitInnerStacks (scalarInputBits words) := by
  rfl

/-- Scalar-leaf halt nested through all three alternative return steps. -/
def scalarReturned
    (words : List Bool × List Bool) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Alternative.firstReturnCfg
        scalarAux attachmentShiftAux
        (Turing.haltList scalarAux.tm
          (scalarResultWord words))))

/-- The scalar returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem scalarReturned_stk
    (words : List Bool × List Bool) :
    (scalarReturned words).stk =
      scalarReturnInnerStacks
        (scalarResultBits words) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem scalarReturned_halted
    (words : List Bool × List Bool) :
    (scalarReturned words).l = none :=
  rfl

/-- A caller-visible scalar entry is exactly the generic returning
subroutine embedding of the nested leaf entry. -/
theorem scalarEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List Bool) :
    cfg (.inr scalarMainLabel)
        outerState contents
        inner.initialState
        (scalarEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (scalarEntry words) := by
  unfold cfg TM2Subroutine.liftCfg scalarEntry
    scalarInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- Run one completed scalar-addition client inside the record host. The
three administrative steps are the three left-branch returns in the
balanced alternative tree. -/
def scalarCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr scalarMainLabel)
        outerState contents
        inner.initialState
        (scalarEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (scalarReturned words).var
          (scalarReturned words).stk))
      (scalarWitness.time.eval
          (scalarInputBits words).length + 3) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        scalarAux.tm.step
        (Turing.initList scalarAux.tm
          (scalarInputWord words))
        (some
          (Turing.haltList scalarAux.tm
            (scalarResultWord words)))
        (scalarWitness.time.eval
          (scalarInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      scalarAux, scalarInputWord,
      scalarInputBits, scalarResultWord,
      scalarResultBits] using
      scalarWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      scalarAux attachmentShiftAux sourceRun rfl
  have secondLevel :=
    TM2Alternative.first_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel rfl
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [scalarEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (scalarReturned words)
    (scalarReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Attachment-row shift leaf -/

/-- The encoded input of the attachment-shift client. -/
def attachmentShiftInputBits
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List Bool :=
  TM2BinaryAttachmentShiftRow.inputEncoding.encode words

/-- The attachment-shift client input is the framed pair of offsets followed by the encoded row. -/
@[simp]
theorem attachmentShiftInputBits_pair
    (vertex boundary : List Bool)
    (row : List (List Bool)) :
    attachmentShiftInputBits
        ((vertex, boundary), row) =
      productFirstFrame
          (productFirstFrame vertex ++ boundary) ++
        RecordWords.rowEncoding.encode row := by
  rfl

/-- The input of the attachment-shift client, in its input alphabet. -/
def attachmentShiftInputWord
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₀) :=
  (attachmentShiftInputBits words).map
    attachmentShiftAux.inputAlphabet.invFun

/-- The encoded output of the attachment-shift client. -/
def attachmentShiftResultBits
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List Bool :=
  TM2BinaryAttachmentShiftRow.outputEncoding.encode
    (TM2BinaryAttachmentShiftRow.shiftRowWords words)

/-- The attachment-shift client result is the encoding of the shifted row. -/
@[simp]
theorem attachmentShiftResultBits_pair
    (vertex boundary : List Bool)
    (row : List (List Bool)) :
    attachmentShiftResultBits
        ((vertex, boundary), row) =
      RecordWords.rowEncoding.encode
        (TM2BinaryAttachmentShiftRow.shiftRowWords
          ((vertex, boundary), row)) := by
  rfl

/-- The output of the attachment-shift client, in its output alphabet. -/
def attachmentShiftResultWord
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₁) :=
  (attachmentShiftResultBits words).map
    attachmentShiftAux.outputAlphabet.invFun

/-- The configuration of the router on entering the attachment-shift client. -/
def attachmentShiftEntry
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        scalarAux attachmentShiftAux
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputWord words))))

/-- The attachment-shift entry configuration holds the client input bits on its input stack. -/
@[simp]
theorem attachmentShiftEntry_stk
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftEntry words).stk =
      attachmentShiftInitInnerStacks
        (attachmentShiftInputBits words) := by
  rfl

/-- The configuration of the router after the attachment-shift client returns. -/
def attachmentShiftReturned
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        scalarAux attachmentShiftAux
        (Turing.haltList attachmentShiftAux.tm
          (attachmentShiftResultWord words))))

/-- The attachment-shift returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem attachmentShiftReturned_stk
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftReturned words).stk =
      attachmentShiftReturnInnerStacks
        (attachmentShiftResultBits words) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem attachmentShiftReturned_halted
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    (attachmentShiftReturned words).l = none :=
  rfl

/-- The caller configuration at the attachment-shift entry is the lifted client entry
    configuration. -/
theorem attachmentShiftEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    cfg (.inr attachmentShiftMainLabel)
        outerState contents
        inner.initialState
        (attachmentShiftEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (attachmentShiftEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    attachmentShiftEntry attachmentShiftInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- The timed run of the machine through its `attachmentShiftCall` phase from the given
    configuration: the configuration it reaches and a bound on the number of steps. -/
def attachmentShiftCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      TM2BinaryAttachmentShift.OffsetWords ×
        List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr attachmentShiftMainLabel)
        outerState contents
        inner.initialState
        (attachmentShiftEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (attachmentShiftReturned words).var
          (attachmentShiftReturned words).stk))
      (attachmentShiftWitness.time.eval
          (attachmentShiftInputBits words).length + 2) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        attachmentShiftAux.tm.step
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputWord words))
        (some
          (Turing.haltList attachmentShiftAux.tm
            (attachmentShiftResultWord words)))
        (attachmentShiftWitness.time.eval
          (attachmentShiftInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      attachmentShiftAux,
      attachmentShiftInputWord,
      attachmentShiftInputBits,
      attachmentShiftResultWord,
      attachmentShiftResultBits] using
      attachmentShiftWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      scalarAux attachmentShiftAux sourceRun
  have secondLevel :=
    TM2Alternative.first_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel rfl
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [attachmentShiftEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents
    (attachmentShiftReturned words)
    (attachmentShiftReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Flat row-offset leaf -/

/-- The encoded input of the row-offset client. -/
def rowOffsetInputBits
    (words : List Bool × List (List Bool)) :
    List Bool :=
  (TM2RetainedWordRow.inputEncoding
    bitstringEncoding bitstringEncoding).encode words

/-- The row-offset client input is the framed offset followed by the encoded row. -/
@[simp]
theorem rowOffsetInputBits_pair
    (offset : List Bool)
    (row : List (List Bool)) :
    rowOffsetInputBits (offset, row) =
      productFirstFrame offset ++
        RecordWords.rowEncoding.encode row := by
  rfl

/-- The input of the row-offset client, in its input alphabet. -/
def rowOffsetInputWord
    (words : List Bool × List (List Bool)) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₀) :=
  (rowOffsetInputBits words).map
    rowOffsetAux.inputAlphabet.invFun

/-- The encoded output of the row-offset client. -/
def rowOffsetResultBits
    (words : List Bool × List (List Bool)) :
    List Bool :=
  (TM2RetainedWordRow.outputEncoding
    bitstringEncoding).encode
      (TM2BinaryAdditionRow.addOffsetWords words)

/-- The row-offset client result is the encoding of the row with the offset added to every entry. -/
@[simp]
theorem rowOffsetResultBits_pair
    (offset : List Bool)
    (row : List (List Bool)) :
    rowOffsetResultBits (offset, row) =
      RecordWords.rowEncoding.encode
        (TM2BinaryAdditionRow.addOffsetWords
          (offset, row)) := by
  rfl

/-- The output of the row-offset client, in its output alphabet. -/
def rowOffsetResultWord
    (words : List Bool × List (List Bool)) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₁) :=
  (rowOffsetResultBits words).map
    rowOffsetAux.outputAlphabet.invFun

/-- The configuration of the router on entering the row-offset client. -/
def rowOffsetEntry
    (words : List Bool × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstCfg
        rowOffsetAux tableOffsetAux
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputWord words))))

/-- The row-offset entry configuration holds the client input bits on its input stack. -/
@[simp]
theorem rowOffsetEntry_stk
    (words : List Bool × List (List Bool)) :
    (rowOffsetEntry words).stk =
      rowOffsetInitInnerStacks
        (rowOffsetInputBits words) := by
  rfl

/-- The configuration of the router after the row-offset client returns. -/
def rowOffsetReturned
    (words : List Bool × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Alternative.firstReturnCfg
        rowOffsetAux tableOffsetAux
        (Turing.haltList rowOffsetAux.tm
          (rowOffsetResultWord words))))

/-- The row-offset returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem rowOffsetReturned_stk
    (words : List Bool × List (List Bool)) :
    (rowOffsetReturned words).stk =
      rowOffsetReturnInnerStacks
        (rowOffsetResultBits words) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem rowOffsetReturned_halted
    (words : List Bool × List (List Bool)) :
    (rowOffsetReturned words).l = none :=
  rfl

/-- The caller configuration at the row-offset entry is the lifted client entry configuration. -/
theorem rowOffsetEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List (List Bool)) :
    cfg (.inr rowOffsetMainLabel)
        outerState contents
        inner.initialState
        (rowOffsetEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (rowOffsetEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    rowOffsetEntry rowOffsetInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- The timed run of the machine through its `rowOffsetCall` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def rowOffsetCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words : List Bool × List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr rowOffsetMainLabel)
        outerState contents
        inner.initialState
        (rowOffsetEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (rowOffsetReturned words).var
          (rowOffsetReturned words).stk))
      (rowOffsetWitness.time.eval
          (rowOffsetInputBits words).length + 2) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        rowOffsetAux.tm.step
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputWord words))
        (some
          (Turing.haltList rowOffsetAux.tm
            (rowOffsetResultWord words)))
        (rowOffsetWitness.time.eval
          (rowOffsetInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      rowOffsetAux, rowOffsetInputWord,
      rowOffsetInputBits, rowOffsetResultWord,
      rowOffsetResultBits] using
      rowOffsetWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      rowOffsetAux tableOffsetAux sourceRun rfl
  have secondLevel :=
    TM2Alternative.second_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [rowOffsetEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (rowOffsetReturned words)
    (rowOffsetReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Nested table-offset leaf -/

/-- The encoded input of the table-offset client. -/
def tableOffsetInputBits
    (words :
      List Bool × List (List (List Bool))) :
    List Bool :=
  TM2BinaryAdditionTable.inputEncoding.encode words

/-- The table-offset client input is the framed offset followed by the encoded table. -/
@[simp]
theorem tableOffsetInputBits_pair
    (offset : List Bool)
    (table : List (List (List Bool))) :
    tableOffsetInputBits (offset, table) =
      productFirstFrame offset ++
        (listBitEncoding
          RecordWords.rowEncoding).encode table := by
  rfl

/-- The input of the table-offset client, in its input alphabet. -/
def tableOffsetInputWord
    (words :
      List Bool × List (List (List Bool))) :
    List
      (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₀) :=
  (tableOffsetInputBits words).map
    tableOffsetAux.inputAlphabet.invFun

/-- The encoded output of the table-offset client. -/
def tableOffsetResultBits
    (words :
      List Bool × List (List (List Bool))) :
    List Bool :=
  TM2BinaryAdditionTable.outputEncoding.encode
    (TM2BinaryAdditionTable.addOffsetTableWords words)

/-- The table-offset client result is the encoding of the table with the offset added to every
    entry. -/
@[simp]
theorem tableOffsetResultBits_pair
    (offset : List Bool)
    (table : List (List (List Bool))) :
    tableOffsetResultBits (offset, table) =
      (listBitEncoding
        RecordWords.rowEncoding).encode
          (TM2BinaryAdditionTable.addOffsetTableWords
            (offset, table)) := by
  rfl

/-- The output of the table-offset client, in its output alphabet. -/
def tableOffsetResultWord
    (words :
      List Bool × List (List (List Bool))) :
    List
      (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₁) :=
  (tableOffsetResultBits words).map
    tableOffsetAux.outputAlphabet.invFun

/-- The configuration of the router on entering the table-offset client. -/
def tableOffsetEntry
    (words :
      List Bool × List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftFirstCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        rowOffsetAux tableOffsetAux
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputWord words))))

/-- The table-offset entry configuration holds the client input bits on its input stack. -/
@[simp]
theorem tableOffsetEntry_stk
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetEntry words).stk =
      tableOffsetInitInnerStacks
        (tableOffsetInputBits words) := by
  rfl

/-- The configuration of the router after the table-offset client returns. -/
def tableOffsetReturned
    (words :
      List Bool × List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Alternative.firstReturnCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondCfg
        rowOffsetAux tableOffsetAux
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetResultWord words))))

/-- The table-offset returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem tableOffsetReturned_stk
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetReturned words).stk =
      tableOffsetReturnInnerStacks
        (tableOffsetResultBits words) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem tableOffsetReturned_halted
    (words :
      List Bool × List (List (List Bool))) :
    (tableOffsetReturned words).l = none :=
  rfl

/-- The caller configuration at the table-offset entry is the lifted client entry configuration. -/
theorem tableOffsetEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      List Bool × List (List (List Bool))) :
    cfg (.inr tableOffsetMainLabel)
        outerState contents
        inner.initialState
        (tableOffsetEntry words).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (tableOffsetEntry words) := by
  unfold cfg TM2Subroutine.liftCfg
    tableOffsetEntry tableOffsetInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- The timed run of the machine through its `tableOffsetCall` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def tableOffsetCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (words :
      List Bool × List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr tableOffsetMainLabel)
        outerState contents
        inner.initialState
        (tableOffsetEntry words).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (tableOffsetReturned words).var
          (tableOffsetReturned words).stk))
      (tableOffsetWitness.time.eval
          (tableOffsetInputBits words).length + 1) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        tableOffsetAux.tm.step
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputWord words))
        (some
          (Turing.haltList tableOffsetAux.tm
            (tableOffsetResultWord words)))
        (tableOffsetWitness.time.eval
          (tableOffsetInputBits words).length) := by
    simpa [Turing.TM2OutputsInTime,
      tableOffsetAux, tableOffsetInputWord,
      tableOffsetInputBits,
      tableOffsetResultWord,
      tableOffsetResultBits] using
      tableOffsetWitness.outputsFun words
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      rowOffsetAux tableOffsetAux sourceRun
  have secondLevel :=
    TM2Alternative.second_evalsInTime
      scalarAttachmentAux rowTableOffsetAux
      firstLevel
  have alternativeRun :=
    TM2Alternative.first_evalsInTime
      arithmeticAux appendAux secondLevel rfl
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [tableOffsetEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (tableOffsetReturned words)
    (tableOffsetReturned_halted words)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Flat row-append leaf -/

/-- The encoded input of the row-append client. -/
def rowAppendInputBits
    (rows :
      List (List Bool) × List (List Bool)) :
    List Bool :=
  (TM2FramedListAppend.inputEncoding
    bitstringEncoding).encode rows

/-- The row-append client input is the framed first row followed by the encoded second row. -/
@[simp]
theorem rowAppendInputBits_pair
    (first second : List (List Bool)) :
    rowAppendInputBits (first, second) =
      productFirstFrame
          (RecordWords.rowEncoding.encode first) ++
        RecordWords.rowEncoding.encode second := by
  rfl

/-- The input of the row-append client, in its input alphabet. -/
def rowAppendInputWord
    (rows :
      List (List Bool) × List (List Bool)) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₀) :=
  (rowAppendInputBits rows).map
    rowAppendAux.inputAlphabet.invFun

/-- The encoded output of the row-append client. -/
def rowAppendResultBits
    (rows :
      List (List Bool) × List (List Bool)) :
    List Bool :=
  (TM2FramedListAppend.outputEncoding
    bitstringEncoding).encode
      (TM2FramedListAppend.appendValues rows)

/-- The row-append client result is the encoding of the concatenated rows. -/
@[simp]
theorem rowAppendResultBits_pair
    (first second : List (List Bool)) :
    rowAppendResultBits (first, second) =
      RecordWords.rowEncoding.encode
        (first ++ second) := by
  rfl

/-- The output of the row-append client, in its output alphabet. -/
def rowAppendResultWord
    (rows :
      List (List Bool) × List (List Bool)) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₁) :=
  (rowAppendResultBits rows).map
    rowAppendAux.outputAlphabet.invFun

/-- The configuration of the router on entering the row-append client. -/
def rowAppendEntry
    (rows :
      List (List Bool) × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstCfg
      rowAppendAux tableAppendAux
      (Turing.initList rowAppendAux.tm
        (rowAppendInputWord rows)))

/-- The row-append entry configuration holds the client input bits on its input stack. -/
@[simp]
theorem rowAppendEntry_stk
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendEntry rows).stk =
      rowAppendInitInnerStacks
        (rowAppendInputBits rows) := by
  rfl

/-- The configuration of the router after the row-append client returns. -/
def rowAppendReturned
    (rows :
      List (List Bool) × List (List Bool)) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Alternative.firstReturnCfg
      rowAppendAux tableAppendAux
      (Turing.haltList rowAppendAux.tm
        (rowAppendResultWord rows)))

/-- The row-append returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem rowAppendReturned_stk
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendReturned rows).stk =
      rowAppendReturnInnerStacks
        (rowAppendResultBits rows) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem rowAppendReturned_halted
    (rows :
      List (List Bool) × List (List Bool)) :
    (rowAppendReturned rows).l = none :=
  rfl

/-- The caller configuration at the row-append entry is the lifted client entry configuration. -/
theorem rowAppendEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (rows :
      List (List Bool) × List (List Bool)) :
    cfg (.inr rowAppendMainLabel)
        outerState contents
        inner.initialState
        (rowAppendEntry rows).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (rowAppendEntry rows) := by
  unfold cfg TM2Subroutine.liftCfg
    rowAppendEntry rowAppendInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- The timed run of the machine through its `rowAppendCall` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def rowAppendCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (rows :
      List (List Bool) × List (List Bool)) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr rowAppendMainLabel)
        outerState contents
        inner.initialState
        (rowAppendEntry rows).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (rowAppendReturned rows).var
          (rowAppendReturned rows).stk))
      (rowAppendWitness.time.eval
          (rowAppendInputBits rows).length + 1) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        rowAppendAux.tm.step
        (Turing.initList rowAppendAux.tm
          (rowAppendInputWord rows))
        (some
          (Turing.haltList rowAppendAux.tm
            (rowAppendResultWord rows)))
        (rowAppendWitness.time.eval
          (rowAppendInputBits rows).length) := by
    simpa [Turing.TM2OutputsInTime,
      rowAppendAux, rowAppendInputWord,
      rowAppendInputBits, rowAppendResultWord,
      rowAppendResultBits] using
      rowAppendWitness.outputsFun rows
  have firstLevel :=
    TM2Alternative.first_evalsInTime
      rowAppendAux tableAppendAux sourceRun rfl
  have alternativeRun :=
    TM2Alternative.second_evalsInTime
      arithmeticAux appendAux firstLevel
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [rowAppendEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (rowAppendReturned rows)
    (rowAppendReturned_halted rows)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

/-! ## Port-table append leaf -/

/-- The encoded input of the table-append client. -/
def tableAppendInputBits
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List Bool :=
  (TM2FramedListAppend.inputEncoding
    RecordWords.rowEncoding).encode tables

/-- The table-append client input is the framed first table followed by the encoded second table. -/
@[simp]
theorem tableAppendInputBits_pair
    (first second :
      List (List (List Bool))) :
    tableAppendInputBits (first, second) =
      productFirstFrame
          ((listBitEncoding
            RecordWords.rowEncoding).encode first) ++
        (listBitEncoding
          RecordWords.rowEncoding).encode second := by
  rfl

/-- The input of the table-append client, in its input alphabet. -/
def tableAppendInputWord
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List
      (tableAppendAux.tm.Γ tableAppendAux.tm.k₀) :=
  (tableAppendInputBits tables).map
    tableAppendAux.inputAlphabet.invFun

/-- The encoded output of the table-append client. -/
def tableAppendResultBits
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List Bool :=
  (TM2FramedListAppend.outputEncoding
    RecordWords.rowEncoding).encode
      (TM2FramedListAppend.appendValues tables)

/-- The table-append client result is the encoding of the concatenated tables. -/
@[simp]
theorem tableAppendResultBits_pair
    (first second :
      List (List (List Bool))) :
    tableAppendResultBits (first, second) =
      (listBitEncoding
        RecordWords.rowEncoding).encode
          (first ++ second) := by
  rfl

/-- The output of the table-append client, in its output alphabet. -/
def tableAppendResultWord
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    List
      (tableAppendAux.tm.Γ tableAppendAux.tm.k₁) :=
  (tableAppendResultBits tables).map
    tableAppendAux.outputAlphabet.invFun

/-- The configuration of the router on entering the table-append client. -/
def tableAppendEntry
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      rowAppendAux tableAppendAux
      (Turing.initList tableAppendAux.tm
        (tableAppendInputWord tables)))

/-- The table-append entry configuration holds the client input bits on its input stack. -/
@[simp]
theorem tableAppendEntry_stk
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendEntry tables).stk =
      tableAppendInitInnerStacks
        (tableAppendInputBits tables) := by
  rfl

/-- The configuration of the router after the table-append client returns. -/
def tableAppendReturned
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    Turing.TM2.Cfg inner.Γ inner.Λ inner.σ :=
  TM2Composition.Layout.liftSecondCfg
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondCfg
      rowAppendAux tableAppendAux
      (Turing.haltList tableAppendAux.tm
        (tableAppendResultWord tables)))

/-- The table-append returned configuration holds the client result bits on its output stack. -/
@[simp]
theorem tableAppendReturned_stk
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendReturned tables).stk =
      tableAppendReturnInnerStacks
        (tableAppendResultBits tables) := by
  rfl

/-- The returned configuration is halted. -/
@[simp]
theorem tableAppendReturned_halted
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    (tableAppendReturned tables).l = none :=
  rfl

/-- The caller configuration at the table-append entry is the lifted client entry configuration. -/
theorem tableAppendEntry_eq_liftCfg
    (outerState : OuterState)
    (contents : OuterContents)
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    cfg (.inr tableAppendMainLabel)
        outerState contents
        inner.initialState
        (tableAppendEntry tables).stk =
      TM2Subroutine.liftCfg
        inner outerAlphabet .returnDispatch
        outerState (callerStacks contents)
        (tableAppendEntry tables) := by
  unfold cfg TM2Subroutine.liftCfg
    tableAppendEntry tableAppendInputWord
  rw [recordStacks_eq_liftStacks]
  rfl

/-- The timed run of the machine through its `tableAppendCall` phase from the given configuration:
    the configuration it reaches and a bound on the number of steps. -/
def tableAppendCall_evalsInTime
    (outerState : OuterState)
    (contents : OuterContents)
    (tables :
      List (List (List Bool)) ×
        List (List (List Bool))) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inr tableAppendMainLabel)
        outerState contents
        inner.initialState
        (tableAppendEntry tables).stk)
      (some
        (cfg (.inl .returnDispatch)
          outerState contents
          (tableAppendReturned tables).var
          (tableAppendReturned tables).stk))
      (tableAppendWitness.time.eval
        (tableAppendInputBits tables).length) := by
  have sourceRun :
      StateTransition.EvalsToInTime
        tableAppendAux.tm.step
        (Turing.initList tableAppendAux.tm
          (tableAppendInputWord tables))
        (some
          (Turing.haltList tableAppendAux.tm
            (tableAppendResultWord tables)))
        (tableAppendWitness.time.eval
          (tableAppendInputBits tables).length) := by
    simpa [Turing.TM2OutputsInTime,
      tableAppendAux, tableAppendInputWord,
      tableAppendInputBits,
      tableAppendResultWord,
      tableAppendResultBits] using
      tableAppendWitness.outputsFun tables
  have firstLevel :=
    TM2Alternative.second_evalsInTime
      rowAppendAux tableAppendAux sourceRun
  have alternativeRun :=
    TM2Alternative.second_evalsInTime
      arithmeticAux appendAux firstLevel
  have lifted :=
    TM2Subroutine.evalsInTime
      inner outerAlphabet .returnDispatch
      outerProgram outerState
      (callerStacks contents)
      alternativeRun
  rw [tableAppendEntry_eq_liftCfg]
  rw [returnCfg_eq_liftCfg
    outerState contents (tableAppendReturned tables)
    (tableAppendReturned_halted tables)]
  change
    StateTransition.EvalsToInTime
      (Turing.TM2.step
        (TM2Subroutine.program inner outerAlphabet
          .returnDispatch outerProgram))
      _ _ _
  exact lifted

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
