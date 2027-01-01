module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.Calls

/-!
# Local port-table preparation transitions

This module keeps the final table-only one-step equations separate from the
fixed-field router audit.  It covers the simple-product builders for the
nested table-offset and table-append leaves.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-- Equality on `inner.K` is decidable. -/
local instance tableLocalInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Nested table-offset preparation -/

/-- While moving the table field for the offset client, the machine moves one bit to the client
    input. -/
theorem step_moveTableOffset_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg (.inl (.moveField .offsetTable))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg (.inl (.moveField .offsetTable))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- When the table field is moved, the machine starts the offset client's prefix. -/
theorem step_moveTableOffset_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.moveField .offsetTable))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix .offsetTable))
          { buffer := none,
            action := .offsetTable }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The offset client's prefix begins with the product delimiter on its input stack. -/
theorem step_beginTableOffsetPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix .offsetTable))
          outerState contents innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState contents innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- While building the offset client's prefix, the machine copies one bit of the retained scalar. -/
theorem step_buildTableOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableOffsetInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            tableOffsetInputStack
            (tableOffsetAux.inputAlphabet.invFun false ::
              tableOffsetAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, pushClientBit,
    clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- When the retained scalar is copied, the machine starts restoring it. -/
theorem step_buildTableOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .offsetTable))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          { outerState with buffer := none }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- The machine restores one bit of the retained scalar for the offset client. -/
theorem step_restoreTableOffsetPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          outerState
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          { outerState with buffer := some bit }
          { contents with
            firstScalar :=
              Function.update contents.firstScalar
                .flag_count (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When the retained scalar is restored, the offset client's input is ready. -/
theorem step_restoreTableOffsetPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .offsetTable))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr tableOffsetMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, clientOfAction,
    clientMainLabel, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-! ## Port-table append preparation -/

/-- While moving the table field for the append client, the machine moves one bit to the client
    input. -/
theorem step_moveTableAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool) (remaining : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg (.inl (.moveField .appendTable))
          outerState
          { contents with
            fieldReverse := bit :: remaining }
          innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg (.inl (.moveField .appendTable))
          { outerState with buffer := some bit }
          { contents with fieldReverse := remaining }
          innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun bit ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    pushClientBit, clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- When the table field is moved, the machine starts the append client's prefix. -/
theorem step_moveTableAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg (.inl (.moveField .appendTable))
          outerState
          { contents with fieldReverse := [] }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.beginSimplePrefix .appendTable))
          { buffer := none,
            action := .appendTable }
          { contents with fieldReverse := [] }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, moveFieldStatement,
    clientOfAction, selectAction, storeOuter]
  rw [recordStacks_update_outer]
  rfl

/-- The append client's prefix begins with the product delimiter on its input stack. -/
theorem step_beginTableAppendPrefix
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.beginSimplePrefix .appendTable))
          outerState contents innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState contents innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun true ::
              clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, beginSimplePrefixStatement,
    pushClientBit, clientOfAction]
  rw [recordStacks_update_inner]
  simp
  rfl

/-- While building the append client's prefix, the machine copies one bit of the retained first
    table. -/
theorem step_buildTableAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack))
    (clientBits :
      List (inner.Γ tableAppendInputStack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag (bit :: remaining)
            retainScratch := scratch }
          innerState
          (Function.update innerStacks
            tableAppendInputStack clientBits)) =
      some
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag remaining
            retainScratch := bit :: scratch }
          innerState
          (Function.update innerStacks
            tableAppendInputStack
            (tableAppendAux.inputAlphabet.invFun false ::
              tableAppendAux.inputAlphabet.invFun bit ::
                clientBits))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, pushClientBit,
    clientOfAction, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer,
    recordStacks_update_inner]
  simp [OuterContents.set]
  rfl

/-- When the retained first table is copied, the machine starts restoring it. -/
theorem step_buildTableAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (scratch : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.buildSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag []
            retainScratch := scratch }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          { outerState with buffer := none }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag []
            retainScratch := scratch }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, buildSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- The machine restores one bit of the retained first table for the append client. -/
theorem step_restoreTableAppendPrefix_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (bit : Bool)
    (remaining restored : List Bool)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          outerState
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag restored
            retainScratch := bit :: remaining }
          innerState innerStacks) =
      some
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          { outerState with buffer := some bit }
          { contents with
            firstList :=
              Function.update contents.firstList
                .portFlag (bit :: restored)
            retainScratch := remaining }
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, storeOuter]
  rw [recordStacks_update_outer,
    recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When the retained first table is restored, the append client's input is ready. -/
theorem step_restoreTableAppendPrefix_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.step
        (cfg
          (.inl
            (.restoreSimplePrefix .appendTable))
          outerState
          { contents with retainScratch := [] }
          innerState innerStacks) =
      some
        (cfg (.inr tableAppendMainLabel)
          { outerState with buffer := none }
          { contents with retainScratch := [] }
          inner.initialState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, restoreSimplePrefixStatement,
    simpleSourceStack, clientOfAction,
    clientMainLabel, storeOuter]
  rw [recordStacks_update_outer]
  rfl

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
