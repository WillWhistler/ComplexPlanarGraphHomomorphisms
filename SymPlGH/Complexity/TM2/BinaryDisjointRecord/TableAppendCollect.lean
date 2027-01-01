module

public import SymPlGH.Complexity.TM2.BinaryDisjointRecord.TableAppendPrepare

/-!
# Port-table-append result collection

The table-append client returns the complete output record tail, not a
fixed field.  Its bits are copied directly into the reverse public output
accumulator before cleanup begins.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BinaryDisjointRecord

open Turing
open SymPlGH.Complexity.TM2Run

noncomputable section

/-- Equality on `inner.K` is decidable. -/
local instance tableAppendCollectInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-- The machine collects one bit of the table-append client output into the reversed output. -/
theorem step_collectTableAppend_cons
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bit : Bool)
    (bits outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .appendTable))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (tableAppendReturnInnerStacks
            (bit :: bits))) =
      some
        (cfg (.inl (.collect .appendTable))
          { outerState with buffer := some bit }
          { contents with
            outputReverse := bit :: outputReverse }
          innerState
          (tableAppendReturnInnerStacks bits)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableAppendOutput]
  rw [recordStacks_update_inner,
    tableAppendReturnInnerStacks_pop]
  rw [recordStacks_update_outer]
  simp [OuterContents.set]
  rfl

/-- When the table-append output is collected, cleanup begins. -/
theorem step_collectTableAppend_nil
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (outputReverse : List Bool) :
    machine.step
        (cfg (.inl (.collect .appendTable))
          outerState
          { contents with
            outputReverse := outputReverse }
          innerState
          (tableAppendReturnInnerStacks [])) =
      some
        (cfg
          (.inl
            (.clearFirstScalar .flag_count))
          initialOuterState
          { contents with
            outputReverse := outputReverse }
          inner.initialState emptyInnerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, cfg, TM2Subroutine.program,
    outerProgram, collectStatement,
    storeTableAppendOutput,
    emptyInnerStacks]
  rw [recordStacks_update_inner,
    emptyInnerStacks_update_empty]
  simp [resetControls]
  rfl

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `collectTableAppend` phase from the given
    configuration: the configuration it reaches and a bound on the number of steps. -/
def collectTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (bits outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.collect .appendTable))
        outerState
        { contents with
          outputReverse := outputReverse }
        innerState
        (tableAppendReturnInnerStacks bits))
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flag_count))
          initialOuterState
          { contents with
            outputReverse :=
              bits.reverse ++ outputReverse }
          inner.initialState emptyInnerStacks))
      (bits.length + 1) := by
  induction bits generalizing outerState
      outputReverse with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_collectTableAppend_nil
            contents outerState innerState
            outputReverse))
  | cons bit bits induction =>
      have firstStep :=
        evalsToInTimeOne machine.step
          (step_collectTableAppend_cons
            contents outerState innerState
            bit bits outputReverse)
      have tailRun :=
        induction
          { outerState with buffer := some bit }
          (bit :: outputReverse)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          _ _ _ firstStep
          (by simpa using tailRun)
      simpa [List.reverse_cons,
        List.append_assoc, Nat.add_assoc] using
        complete

set_option backward.proofsInPublic true in
/-- The timed run of the machine through its `dispatchCollectTableAppend` phase from the given
    configuration: the configuration it reaches and a bound on the number of steps. -/
def dispatchCollectTableAppend_evalsInTime
    (contents : OuterContents)
    (outerState : OuterState)
    (innerState : inner.σ)
    (first second :
      List (List (List Bool)))
    (outputReverse : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .returnDispatch)
        { outerState with action := .appendTable }
        { contents with
          outputReverse := outputReverse }
        innerState
        (tableAppendReturned (first, second)).stk)
      (some
        (cfg
          (.inl
            (.clearFirstScalar .flag_count))
          initialOuterState
          { contents with
            outputReverse :=
              ((listBitEncoding
                RecordWords.rowEncoding).encode
                  (first ++ second)).reverse ++
                outputReverse }
          inner.initialState emptyInnerStacks))
      (((listBitEncoding
          RecordWords.rowEncoding).encode
            (first ++ second)).length + 2) := by
  have dispatch :=
    evalsToInTimeOne machine.step
      (step_returnDispatch
        { contents with
          outputReverse := outputReverse }
        { outerState with action := .appendTable }
        innerState
        (tableAppendReturned (first, second)).stk)
  have collect :=
    collectTableAppend_evalsInTime
      contents
      { outerState with action := .appendTable }
      innerState
      (tableAppendResultBits (first, second))
      outputReverse
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step 1
      (tableAppendResultBits
        (first, second)).length.succ
      _ _ _ dispatch
      (by
        simpa [tableAppendReturned_stk] using
          collect)
  convert complete using 1
  all_goals simp [tableAppendResultBits_pair]

end

end SymPlGH.Complexity.TM2BinaryDisjointRecord
