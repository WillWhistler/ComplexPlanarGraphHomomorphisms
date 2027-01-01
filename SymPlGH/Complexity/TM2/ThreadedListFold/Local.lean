module

public import SymPlGH.Complexity.TM2.ThreadedListFold.Representation

/-!
# Local transitions of the threaded framed-list fold

Every caller-visible transition is stated against the complete caller/client
stack invariant.  Client input and output are referenced only through the
standard initial and halted configurations supplied by its witness.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2ThreadedListFold

open Turing

noncomputable section

variable {State Entry : Type}
variable {stateEncoding : BitEncoding State}
variable {entryEncoding : BitEncoding Entry}
variable {step : State × Entry → State}

variable (witness :
  StepWitness stateEncoding entryEncoding step)

/-! ## Initial configuration and input parsing -/

/-- The initial configuration on a word has that word on the input stack and all other stacks
    empty. -/
theorem initList_eq_cfg
    (word : List Bool) :
    Turing.initList (machine witness) word =
      cfg witness (.inl .firstToken) none
        word [] [] []
        (inner witness).initialState
        (emptyInnerStacks witness) := by
  unfold Turing.initList cfg foldStacks
    machine emptyInnerStacks
  congr 1
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

/-- In the first-token phase, a `false` control bit announces a payload bit of the initial state. -/
theorem step_firstToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (false :: bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstPayload)
          (some false) (bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- The machine moves one state bit to the reversed state stack. -/
theorem step_firstPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstPayload) buffer
          (bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .firstToken) (some bit)
          remaining (bit :: stateReverse)
          entryReverse output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- A `true` bit ends the initial state and starts reading the list. -/
theorem step_firstToken_delimiter
    (buffer : OuterState)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .firstToken) buffer
          (true :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some true)
          remaining stateReverse entryReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- In the list-token phase, a `false` control bit announces a payload bit of the current entry. -/
theorem step_listToken_payload
    (buffer : OuterState)
    (bit : Bool)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (false :: bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listPayload)
          (some false) (bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- The machine moves one entry bit to the reversed entry stack. -/
theorem step_listPayload
    (buffer : OuterState)
    (bit : Bool)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listPayload) buffer
          (bit :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listToken) (some bit)
          remaining stateReverse (bit :: entryReverse)
          output innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- In the list-token phase, a `true` bit announces a list control symbol. -/
theorem step_listToken_control
    (buffer : OuterState)
    (second : Bool)
    (remaining stateReverse entryReverse output :
      List Bool)
    (innerState : (inner witness).σ)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    (machine witness).step
        (cfg witness (.inl .listToken) buffer
          (true :: second :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) =
      some
        (cfg witness (.inl .listControl)
          (some true) (second :: remaining)
          stateReverse entryReverse output
          innerState innerStacks) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- A separator ends the current entry and starts moving it to the client input. -/
theorem step_listControl_separator
    (buffer : OuterState)
    (remaining stateReverse entryReverse output :
      List Bool) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          (false :: remaining)
          stateReverse entryReverse output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .moveEntry) (some false)
          remaining stateReverse entryReverse output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- The list terminator ends the fold and starts emitting the state. -/
theorem step_listControl_finish
    (buffer : OuterState)
    (stateReverse output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .listControl) buffer
          [true] stateReverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitState) (some true)
          [] stateReverse [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Client-input preparation -/

/-- The machine moves one entry bit to the client input. -/
theorem step_moveEntry_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input stateReverse output innerInput :
      List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          stateReverse (bit :: remaining) output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .moveEntry) (some bit)
          input stateReverse remaining output
          (inner witness).initialState
          (initInnerStacks witness
            (bit :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  congr 3
  exact
    initInnerStacks_push witness bit innerInput

/-- When the entry is moved, the product delimiter is pushed. -/
theorem step_moveEntry_nil
    (buffer : OuterState)
    (input stateReverse output innerInput :
      List Bool) :
    (machine witness).step
        (cfg witness (.inl .moveEntry) buffer input
          stateReverse [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .pushDelimiter) none input
          stateReverse [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- The machine pushes the product delimiter onto the client input. -/
theorem step_pushDelimiter
    (buffer : OuterState)
    (input stateReverse output innerInput :
      List Bool) :
    (machine witness).step
        (cfg witness (.inl .pushDelimiter) buffer input
          stateReverse [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildState) buffer input
          stateReverse [] output
          (inner witness).initialState
          (initInnerStacks witness
            (true :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg]
  congr 3
  exact
    initInnerStacks_push witness true innerInput

/-- The machine moves one state bit into the client input as a framed bit. -/
theorem step_buildState_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input output innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildState) buffer input
          (bit :: remaining) [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness (.inl .buildState) (some bit)
          input remaining [] output
          (inner witness).initialState
          (initInnerStacks witness
            (false :: bit :: innerInput))) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  congr 3
  exact
    initInnerStacks_push_two witness
      false bit innerInput

/-- When the state is moved, control passes to the client. -/
theorem step_buildState_nil
    (buffer : OuterState)
    (input output innerInput : List Bool) :
    (machine witness).step
        (cfg witness (.inl .buildState) buffer input
          [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) =
      some
        (cfg witness
          (.inr (inner witness).main) none input
          [] [] output
          (inner witness).initialState
          (initInnerStacks witness innerInput)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-! ## Client-output collection -/

/-- The machine moves one client output bit to the reversed state stack. -/
theorem step_collect_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining input stateReverse output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          stateReverse [] output innerState
          (haltInnerStacks witness
            (bit :: remaining))) =
      some
        (cfg witness (.inl .collect) (some bit) input
          (bit :: stateReverse) [] output innerState
          (haltInnerStacks witness remaining)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg,
    storeInnerOutput]
  rfl

/-- When the client output is collected, the scan continues with the next entry. -/
theorem step_collect_nil
    (buffer : OuterState)
    (input stateReverse output : List Bool)
    (innerState : (inner witness).σ) :
    (machine witness).step
        (cfg witness (.inl .collect) buffer input
          stateReverse [] output innerState
          (haltInnerStacks witness [])) =
      some
        (cfg witness (.inl .listToken) none input
          stateReverse [] output innerState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg,
    storeInnerOutput, emptyInnerStacks]
  rfl

/-! ## Final state emission -/

/-- The machine moves one state bit to the output. -/
theorem step_emitState_cons
    (buffer : OuterState)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitState) buffer []
          (bit :: remaining) [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (cfg witness (.inl .emitState) (some bit) []
          remaining [] (bit :: output)
          (inner witness).initialState
          (emptyInnerStacks witness)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, outerProgram,
    TM2Subroutine.program, cfg, storeOuter]
  rfl

/-- When the state is emitted, the machine halts with the output. -/
theorem step_emitState_nil
    (buffer : OuterState)
    (output : List Bool) :
    (machine witness).step
        (cfg witness (.inl .emitState) buffer []
          [] [] output
          (inner witness).initialState
          (emptyInnerStacks witness)) =
      some
        (Turing.haltList (machine witness) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, outerProgram,
    TM2Subroutine.program, cfg, resetState,
    foldStacks, storeOuter]
  congr 2
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> rfl
  | inr stack =>
      rfl

end

end SymPlGH.Complexity.TM2ThreadedListFold
