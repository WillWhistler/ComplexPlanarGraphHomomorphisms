module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.ClientStacks

/-!
# Selected table-client stack families for disjoint union

This module isolates the two nested table leaves used only by the final
port-tail phase: retained flag offset over a table, and opaque append of two
encoded tables.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Equality on `inner.K` is decidable. -/
local instance tableClientStacksInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Nested table-offset leaf -/

/-- The input bits as symbols of the table-offset client. -/
def tableOffsetInputSymbols (bits : List Bool) :
    List (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₀) :=
  bits.map tableOffsetAux.inputAlphabet.invFun

/-- The inner stacks when the table-offset client starts. -/
def tableOffsetInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        rowOffsetAux tableOffsetAux
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputSymbols bits)).stk))

/-- The client input stack of the initial client stacks holds the input symbols of the word. -/
@[simp]
theorem tableOffsetInitInnerStacks_input
    (bits : List Bool) :
    tableOffsetInitInnerStacks bits
        tableOffsetInputStack =
      tableOffsetInputSymbols bits := by
  simp [tableOffsetInitInnerStacks,
    tableOffsetInputStack, tableOffsetInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

/-- The initial client stacks on the empty word are empty. -/
@[simp]
theorem tableOffsetInitInnerStacks_nil :
    tableOffsetInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [tableOffsetInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · simp [tableOffsetInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
        · rcases stack with stack | stack
          · by_cases h :
                stack = tableOffsetAux.tm.k₀
            · subst stack
              simp [tableOffsetInitInnerStacks,
                emptyInnerStacks,
                tableOffsetInputSymbols,
                Turing.initList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks]
            · simp [tableOffsetInitInnerStacks,
                emptyInnerStacks,
                tableOffsetInputSymbols,
                Turing.initList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks,
                h]
          · simp [tableOffsetInitInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
      · simp [tableOffsetInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [tableOffsetInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

/-- Replacing the table-offset input stack by the symbols of a word gives the initial stacks for
    that word. -/
@[simp]
theorem tableOffsetInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks source)
        tableOffsetInputStack
        (tableOffsetInputSymbols target) =
      tableOffsetInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList tableOffsetAux.tm
            (tableOffsetInputSymbols source)).stk
          tableOffsetAux.tm.k₀
          (tableOffsetInputSymbols target) =
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableOffsetAux.tm.k₀
    · subst stack
      simp [Turing.initList, tableOffsetInputSymbols]
    · simp [Turing.initList,
        tableOffsetInputSymbols, h]
  unfold tableOffsetInitInnerStacks
    tableOffsetInputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

/-- Pushing one bit on the table-offset input stack gives the initial stacks for the extended word. -/
@[simp]
theorem tableOffsetInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks bits)
        tableOffsetInputStack
        (tableOffsetAux.inputAlphabet.invFun bit ::
          tableOffsetInputSymbols bits) =
      tableOffsetInitInnerStacks
        (bit :: bits) := by
  simpa [tableOffsetInputSymbols] using
    tableOffsetInitInnerStacks_update bits
      (bit :: bits)

/-- Pushing two bits on the table-offset input stack gives the initial stacks for the extended
    word. -/
@[simp]
theorem tableOffsetInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks bits)
        tableOffsetInputStack
        (tableOffsetAux.inputAlphabet.invFun first ::
          tableOffsetAux.inputAlphabet.invFun second ::
          tableOffsetInputSymbols bits) =
      tableOffsetInitInnerStacks
        (first :: second :: bits) := by
  simpa [tableOffsetInputSymbols] using
    tableOffsetInitInnerStacks_update bits
      (first :: second :: bits)

/-- The output bits as symbols of the table-offset client. -/
def tableOffsetOutputSymbols (bits : List Bool) :
    List (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₁) :=
  bits.map tableOffsetAux.outputAlphabet.invFun

/-- The client symbols of the empty word are empty. -/
@[simp]
theorem tableOffsetOutputSymbols_nil :
    tableOffsetOutputSymbols [] = [] :=
  rfl

/-- The client symbols of `b :: w` are the symbol of `b` followed by those of `w`. -/
@[simp]
theorem tableOffsetOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    tableOffsetOutputSymbols (bit :: bits) =
      tableOffsetAux.outputAlphabet.invFun bit ::
        tableOffsetOutputSymbols bits :=
  rfl

/-- The inner stacks when the table-offset client returns. -/
def tableOffsetReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        rowOffsetAux tableOffsetAux
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetOutputSymbols bits)).stk))

/-- The client output stack of the returned client stacks holds the output symbols of the word. -/
@[simp]
theorem tableOffsetReturnInnerStacks_output
    (bits : List Bool) :
    tableOffsetReturnInnerStacks bits
        tableOffsetOutputStack =
      tableOffsetOutputSymbols bits := by
  simp [tableOffsetReturnInnerStacks,
    tableOffsetOutputStack, tableOffsetOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

/-- The returned client stacks with empty output are empty. -/
@[simp]
theorem tableOffsetReturnInnerStacks_nil :
    tableOffsetReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [tableOffsetReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · simp [tableOffsetReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
        · rcases stack with stack | stack
          · by_cases h :
                stack = tableOffsetAux.tm.k₁
            · subst stack
              simp [tableOffsetReturnInnerStacks,
                emptyInnerStacks,
                tableOffsetOutputSymbols,
                Turing.haltList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks]
            · simp [tableOffsetReturnInnerStacks,
                emptyInnerStacks,
                tableOffsetOutputSymbols,
                Turing.haltList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks,
                h]
          · simp [tableOffsetReturnInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
      · simp [tableOffsetReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [tableOffsetReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

/-- Replacing the client output stack by the symbols of a word gives the returned client stacks for
    that word. -/
@[simp]
theorem tableOffsetReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableOffsetReturnInnerStacks source)
        tableOffsetOutputStack
        (tableOffsetOutputSymbols target) =
      tableOffsetReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList tableOffsetAux.tm
            (tableOffsetOutputSymbols source)).stk
          tableOffsetAux.tm.k₁
          (tableOffsetOutputSymbols target) =
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableOffsetAux.tm.k₁
    · subst stack
      simp [Turing.haltList, tableOffsetOutputSymbols]
    · simp [Turing.haltList,
        tableOffsetOutputSymbols, h]
  unfold tableOffsetReturnInnerStacks
    tableOffsetOutputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

/-- Popping one bit from the table-offset output stack gives the returned stacks for the remaining
    word. -/
@[simp]
theorem tableOffsetReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetReturnInnerStacks (bit :: bits))
        tableOffsetOutputStack
        (tableOffsetOutputSymbols bits) =
      tableOffsetReturnInnerStacks bits :=
  tableOffsetReturnInnerStacks_update
    (bit :: bits) bits

/-! ## Port-table append leaf -/

/-- The input bits as symbols of the table-append client. -/
def tableAppendInputSymbols (bits : List Bool) :
    List (tableAppendAux.tm.Γ tableAppendAux.tm.k₀) :=
  bits.map tableAppendAux.inputAlphabet.invFun

/-- The inner stacks when the table-append client starts. -/
def tableAppendInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      rowAppendAux tableAppendAux
      (Turing.initList tableAppendAux.tm
        (tableAppendInputSymbols bits)).stk)

/-- The client input stack of the initial client stacks holds the input symbols of the word. -/
@[simp]
theorem tableAppendInitInnerStacks_input
    (bits : List Bool) :
    tableAppendInitInnerStacks bits
        tableAppendInputStack =
      tableAppendInputSymbols bits := by
  simp [tableAppendInitInnerStacks,
    tableAppendInputStack, tableAppendInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftSecondStacks]

/-- The initial client stacks on the empty word are empty. -/
@[simp]
theorem tableAppendInitInnerStacks_nil :
    tableAppendInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [tableAppendInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [tableAppendInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = tableAppendAux.tm.k₀
          · subst stack
            simp [tableAppendInitInnerStacks,
              emptyInnerStacks,
              tableAppendInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [tableAppendInitInnerStacks,
              emptyInnerStacks,
              tableAppendInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [tableAppendInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [tableAppendInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

/-- Replacing the table-append input stack by the symbols of a word gives the initial stacks for
    that word. -/
@[simp]
theorem tableAppendInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableAppendInitInnerStacks source)
        tableAppendInputStack
        (tableAppendInputSymbols target) =
      tableAppendInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList tableAppendAux.tm
            (tableAppendInputSymbols source)).stk
          tableAppendAux.tm.k₀
          (tableAppendInputSymbols target) =
        (Turing.initList tableAppendAux.tm
          (tableAppendInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableAppendAux.tm.k₀
    · subst stack
      simp [Turing.initList, tableAppendInputSymbols]
    · simp [Turing.initList,
        tableAppendInputSymbols, h]
  unfold tableAppendInitInnerStacks
    tableAppendInputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

/-- Pushing one bit on the table-append input stack gives the initial stacks for the extended word. -/
@[simp]
theorem tableAppendInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableAppendInitInnerStacks bits)
        tableAppendInputStack
        (tableAppendAux.inputAlphabet.invFun bit ::
          tableAppendInputSymbols bits) =
      tableAppendInitInnerStacks
        (bit :: bits) := by
  simpa [tableAppendInputSymbols] using
    tableAppendInitInnerStacks_update bits
      (bit :: bits)

/-- Pushing two bits on the table-append input stack gives the initial stacks for the extended
    word. -/
@[simp]
theorem tableAppendInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (tableAppendInitInnerStacks bits)
        tableAppendInputStack
        (tableAppendAux.inputAlphabet.invFun first ::
          tableAppendAux.inputAlphabet.invFun second ::
          tableAppendInputSymbols bits) =
      tableAppendInitInnerStacks
        (first :: second :: bits) := by
  simpa [tableAppendInputSymbols] using
    tableAppendInitInnerStacks_update bits
      (first :: second :: bits)

/-- The output bits as symbols of the table-append client. -/
def tableAppendOutputSymbols (bits : List Bool) :
    List (tableAppendAux.tm.Γ tableAppendAux.tm.k₁) :=
  bits.map tableAppendAux.outputAlphabet.invFun

/-- The client symbols of the empty word are empty. -/
@[simp]
theorem tableAppendOutputSymbols_nil :
    tableAppendOutputSymbols [] = [] :=
  rfl

/-- The client symbols of `b :: w` are the symbol of `b` followed by those of `w`. -/
@[simp]
theorem tableAppendOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    tableAppendOutputSymbols (bit :: bits) =
      tableAppendAux.outputAlphabet.invFun bit ::
        tableAppendOutputSymbols bits :=
  rfl

/-- The inner stacks when the table-append client returns. -/
def tableAppendReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      rowAppendAux tableAppendAux
      (Turing.haltList tableAppendAux.tm
        (tableAppendOutputSymbols bits)).stk)

/-- The client output stack of the returned client stacks holds the output symbols of the word. -/
@[simp]
theorem tableAppendReturnInnerStacks_output
    (bits : List Bool) :
    tableAppendReturnInnerStacks bits
        tableAppendOutputStack =
      tableAppendOutputSymbols bits := by
  simp [tableAppendReturnInnerStacks,
    tableAppendOutputStack, tableAppendOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftSecondStacks]

/-- The returned client stacks with empty output are empty. -/
@[simp]
theorem tableAppendReturnInnerStacks_nil :
    tableAppendReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [tableAppendReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [tableAppendReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = tableAppendAux.tm.k₁
          · subst stack
            simp [tableAppendReturnInnerStacks,
              emptyInnerStacks,
              tableAppendOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [tableAppendReturnInnerStacks,
              emptyInnerStacks,
              tableAppendOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [tableAppendReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [tableAppendReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

/-- Replacing the client output stack by the symbols of a word gives the returned client stacks for
    that word. -/
@[simp]
theorem tableAppendReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableAppendReturnInnerStacks source)
        tableAppendOutputStack
        (tableAppendOutputSymbols target) =
      tableAppendReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList tableAppendAux.tm
            (tableAppendOutputSymbols source)).stk
          tableAppendAux.tm.k₁
          (tableAppendOutputSymbols target) =
        (Turing.haltList tableAppendAux.tm
          (tableAppendOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableAppendAux.tm.k₁
    · subst stack
      simp [Turing.haltList, tableAppendOutputSymbols]
    · simp [Turing.haltList,
        tableAppendOutputSymbols, h]
  unfold tableAppendReturnInnerStacks
    tableAppendOutputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

/-- Popping one bit from the table-append output stack gives the returned stacks for the remaining
    word. -/
@[simp]
theorem tableAppendReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableAppendReturnInnerStacks (bit :: bits))
        tableAppendOutputStack
        (tableAppendOutputSymbols bits) =
      tableAppendReturnInnerStacks bits :=
  tableAppendReturnInnerStacks_update
    (bit :: bits) bits

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
