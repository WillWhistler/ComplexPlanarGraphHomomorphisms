module

public import SymPlGH.Complexity.TM2.BinaryCompressOne.Definition

/-!
# Binary one-index compression: local transitions

Every reachable control edge of the compression machine is stated here as
an equality of complete configurations.  Later recursive run proofs depend
only on these equations, not on unfolding the finite program.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryCompressOne

open Turing
open SymPlGH.Complexity.TM2BinaryComparison

/-! ## Product parsing and alignment -/

/-- In the first-token phase, a `false` control bit announces a payload bit and moves to the
    payload phase. -/
theorem step_firstToken_payload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned decrement preserved output :
      List Bool) :
    machine.step
        (cfg .firstToken state
          (false :: bit :: remaining)
          reverse aligned decrement preserved output) =
      some
        (cfg .firstPayload
          (storeFirst state (some false))
          (bit :: remaining)
          reverse aligned decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- In the first-payload phase, the machine reverses one payload bit onto the reverse stack and
    returns to the token phase. -/
theorem step_firstPayload
    (state : State)
    (bit : Bool)
    (remaining reverse aligned decrement preserved output :
      List Bool) :
    machine.step
        (cfg .firstPayload state
          (bit :: remaining)
          reverse aligned decrement preserved output) =
      some
        (cfg .firstToken
          (storeFirst state (some bit))
          remaining (bit :: reverse)
          aligned decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- In the first-token phase, a `true` bit ends the first word and starts alignment. -/
theorem step_firstToken_delimiter
    (state : State)
    (remaining reverse aligned decrement preserved output :
      List Bool) :
    machine.step
        (cfg .firstToken state
          (true :: remaining)
          reverse aligned decrement preserved output) =
      some
        (cfg .align
          (storeFirst state (some true))
          remaining reverse aligned decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- In the alignment phase, the machine moves one bit of the reversed first word from the reverse
    stack to the aligned stack. -/
theorem step_align_cons
    (state : State)
    (bit : Bool)
    (remaining input aligned decrement preserved output :
      List Bool) :
    machine.step
        (cfg .align state input
          (bit :: remaining) aligned decrement preserved output) =
      some
        (cfg .align
          (storeFirst state (some bit))
          input remaining (bit :: aligned)
          decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the reverse stack is empty, alignment ends and the comparison columns begin. -/
theorem step_align_nil
    (state : State)
    (input aligned decrement preserved output : List Bool) :
    machine.step
        (cfg .align state input
          [] aligned decrement preserved output) =
      some
        (cfg .columnFirst
          (storeFirst state none)
          input [] aligned decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-! ## Retaining comparison scan -/

/-- In a comparison column, the machine reads the next bit of the first operand, keeping the
    borrow. -/
theorem step_columnFirst_cons
    (borrow first : Bool)
    (firsts second reverse decrement preserved output :
      List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse (first :: firsts)
          decrement preserved output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          second reverse firsts decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    columnState, storeFirst]
  rfl

/-- In a comparison column with the first operand exhausted, the machine reads a zero bit, keeping
    the borrow. -/
theorem step_columnFirst_nil
    (borrow : Bool)
    (second reverse decrement preserved output : List Bool) :
    machine.step
        (cfg .columnFirst (columnState borrow)
          second reverse [] decrement preserved output) =
      some
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          second reverse [] decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    columnState, storeFirst]
  rfl

/-- A column with only the first operand bit present only updates the borrow; no bit is recorded. -/
theorem step_columnSecond_firstOnly
    (borrow first : Bool)
    (firsts reverse decrement preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          [] reverse firsts decrement preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first false))
          [] reverse firsts decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

/-- A column with only the second operand bit present pushes that bit onto the preserved stack and
    updates the borrow. -/
theorem step_columnSecond_secondOnly
    (borrow second : Bool)
    (seconds reverse decrement preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := none
            second := none }
          (second :: seconds) reverse []
          decrement preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow false second))
          seconds reverse [] decrement
          (second :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

/-- A column with both operand bits present pushes the second bit onto the preserved stack and
    updates the borrow. -/
theorem step_columnSecond_both
    (borrow first second : Bool)
    (firsts seconds reverse decrement preserved output :
      List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := borrow
            first := some first
            second := none }
          (second :: seconds) reverse firsts
          decrement preserved output) =
      some
        (cfg .columnFirst
          (columnState
            (binaryBorrowStep borrow first second))
          seconds reverse firsts decrement
          (second :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeSecond, advanceBorrow, columnState]
  rfl

/-- When both operands are exhausted with a borrow, the machine moves to the phase that reverses
    the preserved bits. -/
theorem step_columnSecond_finish_borrow
    (decrement preserved output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := true
            first := none
            second := none }
          [] [] [] decrement preserved output) =
      some
        (cfg .reversePreserved
          { borrow := true
            first := none
            second := none }
          [] [] [] decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeSecond]
  rfl

/-- When both operands are exhausted without a borrow, the machine moves to the phase that trims
    the preserved bits. -/
theorem step_columnSecond_finish_noBorrow
    (decrement preserved output : List Bool) :
    machine.step
        (cfg .columnSecond
          { borrow := false
            first := none
            second := none }
          [] [] [] decrement preserved output) =
      some
        (cfg .trimPreserved
          { borrow := false
            first := none
            second := none }
          [] [] [] decrement preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeSecond]
  rfl

/-! ## Reverse and one-unit decrement -/

/-- The machine moves one preserved bit to the decrement stack. -/
theorem step_reversePreserved_cons
    (state : State)
    (bit : Bool)
    (remaining decrement output : List Bool) :
    machine.step
        (cfg .reversePreserved state
          [] [] [] decrement (bit :: remaining) output) =
      some
        (cfg .reversePreserved
          (storeFirst state (some bit))
          [] [] [] (bit :: decrement) remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the preserved word is moved, decrementing begins with a borrow. -/
theorem step_reversePreserved_nil
    (state : State)
    (decrement output : List Bool) :
    machine.step
        (cfg .reversePreserved state
          [] [] [] decrement [] output) =
      some
        (cfg .decrement (columnState true)
          [] [] [] decrement [] output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst, columnState]
  rfl

/-- Decrementing turns a zero bit into one and keeps the borrow. -/
theorem step_decrement_false
    (state : State)
    (remaining preserved output : List Bool) :
    machine.step
        (cfg .decrement state
          [] [] [] (false :: remaining) preserved output) =
      some
        (cfg .decrement
          (storeFirst state (some false))
          [] [] [] remaining (true :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- Decrementing turns a one bit into zero and stops the borrow. -/
theorem step_decrement_true
    (state : State)
    (remaining preserved output : List Bool) :
    machine.step
        (cfg .decrement state
          [] [] [] (true :: remaining) preserved output) =
      some
        (cfg .copyRemainder
          (storeFirst state (some true))
          [] [] [] remaining (false :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the word is exhausted during decrementing, the preserved word is discarded. -/
theorem step_decrement_nil
    (state : State)
    (preserved output : List Bool) :
    machine.step
        (cfg .decrement state
          [] [] [] [] preserved output) =
      some
        (cfg .discardPreserved
          (storeFirst state none)
          [] [] [] [] preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- After the borrow stops, the machine copies one remaining bit unchanged. -/
theorem step_copyRemainder_cons
    (state : State)
    (bit : Bool)
    (remaining preserved output : List Bool) :
    machine.step
        (cfg .copyRemainder state
          [] [] [] (bit :: remaining) preserved output) =
      some
        (cfg .copyRemainder
          (storeFirst state (some bit))
          [] [] [] remaining (bit :: preserved) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the remainder is copied, trimming of leading zeros begins. -/
theorem step_copyRemainder_nil
    (state : State)
    (preserved output : List Bool) :
    machine.step
        (cfg .copyRemainder state
          [] [] [] [] preserved output) =
      some
        (cfg .trimPreserved
          (storeFirst state none)
          [] [] [] [] preserved output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-! ## Cleanup and canonical emission -/

/-- The machine discards one preserved bit. -/
theorem step_discardPreserved_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .discardPreserved state
          [] [] [] [] (bit :: remaining) output) =
      some
        (cfg .discardPreserved
          (storeFirst state (some bit))
          [] [] [] [] remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the preserved word is discarded, the machine halts with the output. -/
theorem step_discardPreserved_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .discardPreserved state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, compressionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Trimming drops a leading zero bit. -/
theorem step_trimPreserved_false
    (state : State)
    (remaining output : List Bool) :
    machine.step
        (cfg .trimPreserved state
          [] [] [] [] (false :: remaining) output) =
      some
        (cfg .trimPreserved
          (storeFirst state (some false))
          [] [] [] [] remaining output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- Trimming writes the first one bit to the output and starts emitting. -/
theorem step_trimPreserved_true
    (state : State)
    (remaining output : List Bool) :
    machine.step
        (cfg .trimPreserved state
          [] [] [] [] (true :: remaining) output) =
      some
        (cfg .emitPreserved
          (storeFirst state (some true))
          [] [] [] [] remaining (true :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When only zeros remain, trimming halts with the output. -/
theorem step_trimPreserved_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .trimPreserved state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, compressionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The machine writes one preserved bit to the output. -/
theorem step_emitPreserved_cons
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    machine.step
        (cfg .emitPreserved state
          [] [] [] [] (bit :: remaining) output) =
      some
        (cfg .emitPreserved
          (storeFirst state (some bit))
          [] [] [] [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, machineFor, cfg, compressionStacks,
    storeFirst]
  rfl

/-- When the preserved word is emitted, the machine halts with the output. -/
theorem step_emitPreserved_nil
    (state : State)
    (output : List Bool) :
    machine.step
        (cfg .emitPreserved state
          [] [] [] [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, machineFor,
    cfg, compressionStacks, storeFirst,
    Operation.initialBorrow]
  congr 2
  funext stack
  cases stack <;> rfl

end SymPlGH.Complexity.TM2BinaryCompressOne
