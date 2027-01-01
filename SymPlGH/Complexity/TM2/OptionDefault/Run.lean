module

public import SymPlGH.Complexity.TM2.OptionDefault.Definition

/-!
# Exact runs of encoded option defaulting

The machine has two canonical paths.

* `none` selects a fixed finite-control writer for the default word;
* `some value` copies the opaque payload through a reversal stack.

This file exposes every local transition and the two complete exact runs.
No decoding property of the payload encoding is used by the machine.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2OptionDefault

open Turing
open SymPlGH.Complexity.TM2Run

/-! ## Stack updates and initial configuration -/

/-- Replacing the `input` stack of the configuration replaces that argument. -/
@[simp]
theorem optionStacks_update_input
    (input replacement reverse output : List Bool) :
    Function.update
        (optionStacks input reverse output)
        .input replacement =
      optionStacks replacement reverse output := by
  funext stack
  cases stack <;> simp [optionStacks]

/-- Replacing the `reverse` stack of the configuration replaces that argument. -/
@[simp]
theorem optionStacks_update_reverse
    (input reverse replacement output : List Bool) :
    Function.update
        (optionStacks input reverse output)
        .reverse replacement =
      optionStacks input replacement output := by
  funext stack
  cases stack <;> simp [optionStacks]

/-- Replacing the `output` stack of the configuration replaces that argument. -/
@[simp]
theorem optionStacks_update_output
    (input reverse output replacement : List Bool) :
    Function.update
        (optionStacks input reverse output)
        .output replacement =
      optionStacks input reverse replacement := by
  funext stack
  cases stack <;> simp [optionStacks]

/-- The initial configuration on a word starts at the tag phase. -/
theorem initList_eq_baseCfg
    (defaultWord input : List Bool) :
    Turing.initList (machine defaultWord) input =
      baseCfg defaultWord .tag none input [] [] := by
  unfold Turing.initList baseCfg optionStacks
  congr 1
  funext stack
  cases stack <;> rfl

/-! ## Canonical tag transitions -/

/-- On the code of `none`, the machine starts writing the default word. -/
theorem step_tag_none
    (defaultWord output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .tag none
          [false] [] output) =
      some
        (writeCfg defaultWord
          (initialDefaultSuffix defaultWord)
          output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, baseCfg, writeCfg]
  rfl

/-- On the code of `some`, the machine starts reversing the payload. -/
theorem step_tag_some
    (defaultWord payload reverse output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .tag none
          (true :: payload) reverse output) =
      some
        (baseCfg defaultWord .reverseSome
          (some true) payload reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, baseCfg]
  rfl

/-! ## Opaque `some` payload transitions -/

/-- The machine moves one payload bit to the reverse stack. -/
theorem step_reverseSome_cons
    (defaultWord : List Bool)
    (state : State)
    (bit : Bool)
    (remaining reverse output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .reverseSome state
          (bit :: remaining) reverse output) =
      some
        (baseCfg defaultWord .reverseSome
          (some bit) remaining
          (bit :: reverse) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, baseCfg]
  rfl

/-- When the payload is reversed, the machine emits it. -/
theorem step_reverseSome_nil
    (defaultWord : List Bool)
    (state : State)
    (reverse output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .reverseSome state
          [] reverse output) =
      some
        (baseCfg defaultWord .emitSome none
          [] reverse output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, baseCfg]
  rfl

/-- The machine moves one payload bit to the output. -/
theorem step_emitSome_cons
    (defaultWord : List Bool)
    (state : State)
    (bit : Bool)
    (remaining output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .emitSome state
          [] (bit :: remaining) output) =
      some
        (baseCfg defaultWord .emitSome
          (some bit) [] remaining
          (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, baseCfg]
  rfl

/-- When the payload is emitted, the machine halts with the output. -/
theorem step_emitSome_nil
    (defaultWord : List Bool)
    (state : State)
    (output : List Bool) :
    (machine defaultWord).step
        (baseCfg defaultWord .emitSome state
          [] [] output) =
      some
        (Turing.haltList
          (machine defaultWord) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine,
    baseCfg, optionStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Fixed-default writer transitions -/

/-- The default writer emits the next bit of the default word. -/
theorem step_write_cons
    (defaultWord : List Bool)
    (bit : Bool)
    (remaining output : List Bool)
    (hsuffix :
      bit :: remaining ∈
        defaultSuffixes defaultWord) :
    (machine defaultWord).step
        (writeCfg defaultWord
          ⟨bit :: remaining, hsuffix⟩ output) =
      some
        (writeCfg defaultWord
          (tailDefaultSuffix defaultWord
            ⟨bit :: remaining, hsuffix⟩)
          (bit :: output)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, writeCfg]
  rfl

/-- When the default word is written, the machine halts with the output. -/
theorem step_write_nil
    (defaultWord output : List Bool)
    (hsuffix :
      [] ∈ defaultSuffixes defaultWord) :
    (machine defaultWord).step
        (writeCfg defaultWord
          ⟨[], hsuffix⟩ output) =
      some
        (Turing.haltList
          (machine defaultWord) output) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine,
    writeCfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Recursive path runs -/

/-- The timed run of the machine through its `reverseSome` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def reverseSome_evalsInTime
    (defaultWord : List Bool)
    (state : State)
    (payload reverse output : List Bool) :
    StateTransition.EvalsToInTime
      (machine defaultWord).step
      (baseCfg defaultWord .reverseSome state
        payload reverse output)
      (some
        (baseCfg defaultWord .emitSome none
          [] (payload.reverse ++ reverse) output))
      (payload.length + 1) := by
  induction payload generalizing state reverse with
  | nil =>
      simpa using
        (evalsToInTimeOne
          (machine defaultWord).step
          (step_reverseSome_nil
            defaultWord state reverse output))
  | cons bit payload induction =>
      have first :=
        evalsToInTimeOne
          (machine defaultWord).step
          (step_reverseSome_cons
            defaultWord state bit
            payload reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine defaultWord).step
          1 (payload.length + 1)
          (baseCfg defaultWord .reverseSome state
            (bit :: payload) reverse output)
          (baseCfg defaultWord .reverseSome
            (some bit) payload
            (bit :: reverse) output)
          (some
            (baseCfg defaultWord .emitSome none
              []
              (payload.reverse ++ bit :: reverse)
              output))
          first
          (induction (some bit) (bit :: reverse))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- The timed run of the machine through its `emitSome` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def emitSome_evalsInTime
    (defaultWord : List Bool)
    (state : State)
    (reverse output : List Bool) :
    StateTransition.EvalsToInTime
      (machine defaultWord).step
      (baseCfg defaultWord .emitSome state
        [] reverse output)
      (some
        (Turing.haltList
          (machine defaultWord)
          (reverse.reverse ++ output)))
      (reverse.length + 1) := by
  induction reverse generalizing state output with
  | nil =>
      simpa using
        (evalsToInTimeOne
          (machine defaultWord).step
          (step_emitSome_nil
            defaultWord state output))
  | cons bit reverse induction =>
      have first :=
        evalsToInTimeOne
          (machine defaultWord).step
          (step_emitSome_cons
            defaultWord state bit reverse output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine defaultWord).step
          1 (reverse.length + 1)
          (baseCfg defaultWord .emitSome state
            [] (bit :: reverse) output)
          (baseCfg defaultWord .emitSome
            (some bit) [] reverse
            (bit :: output))
          (some
            (Turing.haltList
              (machine defaultWord)
              (reverse.reverse ++ bit :: output)))
          first
          (induction (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- The timed run of the machine through its `write` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def write_evalsInTime
    (defaultWord remaining output : List Bool)
    (hsuffix :
      remaining ∈ defaultSuffixes defaultWord) :
    StateTransition.EvalsToInTime
      (machine defaultWord).step
      (writeCfg defaultWord
        ⟨remaining, hsuffix⟩ output)
      (some
        (Turing.haltList
          (machine defaultWord)
          (remaining.reverse ++ output)))
      (remaining.length + 1) := by
  induction remaining generalizing output with
  | nil =>
      simpa using
        (evalsToInTimeOne
          (machine defaultWord).step
          (step_write_nil
            defaultWord output hsuffix))
  | cons bit remaining induction =>
      have htail :
          remaining ∈
            defaultSuffixes defaultWord :=
        tail_mem_defaultSuffixes
          defaultWord (bit :: remaining) hsuffix
      have hnext :
          tailDefaultSuffix defaultWord
              ⟨bit :: remaining, hsuffix⟩ =
            (⟨remaining, htail⟩ :
              DefaultSuffix defaultWord) := by
        apply Subtype.ext
        rfl
      have first :
          StateTransition.EvalsToInTime
            (machine defaultWord).step
            (writeCfg defaultWord
              ⟨bit :: remaining, hsuffix⟩ output)
            (some
              (writeCfg defaultWord
                ⟨remaining, htail⟩
                (bit :: output)))
            1 := by
        rw [← hnext]
        exact
          evalsToInTimeOne
            (machine defaultWord).step
            (step_write_cons
              defaultWord bit remaining
              output hsuffix)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine defaultWord).step
          1 (remaining.length + 1)
          (writeCfg defaultWord
            ⟨bit :: remaining, hsuffix⟩ output)
          (writeCfg defaultWord
            ⟨remaining, htail⟩
            (bit :: output))
          (some
            (Turing.haltList
              (machine defaultWord)
              (remaining.reverse ++
                bit :: output)))
          first
          (induction (bit :: output) htail)
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-! ## Complete canonical runs -/

/-- The timed run of the machine from the initial configuration on `[false]`, the code of `none`,
    to the halting configuration with output `defaultWord`, within `defaultWord.length + 2` steps. -/
def defaultNone_evalsInTime
    (defaultWord : List Bool) :
    StateTransition.EvalsToInTime
      (machine defaultWord).step
      (Turing.initList
        (machine defaultWord) [false])
      (some
        (Turing.haltList
          (machine defaultWord) defaultWord))
      (defaultWord.length + 2) := by
  rw [initList_eq_baseCfg]
  have tag :=
    evalsToInTimeOne
      (machine defaultWord).step
      (step_tag_none defaultWord [])
  have writer :=
    write_evalsInTime
      defaultWord defaultWord.reverse []
      (initialDefaultSuffix defaultWord).property
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine defaultWord).step
      1 (defaultWord.reverse.length + 1)
      (baseCfg defaultWord .tag none
        [false] [] [])
      (writeCfg defaultWord
        (initialDefaultSuffix defaultWord) [])
      (some
        (Turing.haltList
          (machine defaultWord) defaultWord))
      tag
      (by
        simpa [initialDefaultSuffix] using writer)
  simpa using complete

/-- The timed run of the machine from the initial configuration on `true :: payload` to the halting
    configuration with output `payload`, within `2 * payload.length + 3` steps. -/
def defaultSome_evalsInTime
    (defaultWord payload : List Bool) :
    StateTransition.EvalsToInTime
      (machine defaultWord).step
      (Turing.initList
        (machine defaultWord)
        (true :: payload))
      (some
        (Turing.haltList
          (machine defaultWord) payload))
      (2 * payload.length + 3) := by
  rw [initList_eq_baseCfg]
  have tag :=
    evalsToInTimeOne
      (machine defaultWord).step
      (step_tag_some defaultWord payload [] [])
  have reverseRun :=
    reverseSome_evalsInTime
      defaultWord (some true) payload [] []
  have emitRun :=
    emitSome_evalsInTime
      defaultWord none payload.reverse []
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      (machine defaultWord).step
      1 (payload.length + 1)
      (baseCfg defaultWord .tag none
        (true :: payload) [] [])
      (baseCfg defaultWord .reverseSome
        (some true) payload [] [])
      (some
        (baseCfg defaultWord .emitSome none
          [] payload.reverse []))
      tag
      (by simpa using reverseRun)
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine defaultWord).step
      (payload.length + 2)
      (payload.reverse.length + 1)
      (baseCfg defaultWord .tag none
        (true :: payload) [] [])
      (baseCfg defaultWord .emitSome none
        [] payload.reverse [])
      (some
        (Turing.haltList
          (machine defaultWord) payload))
      (by simpa using firstTwo)
      (by simpa using emitRun)
  convert complete using 1
  simp
  omega

/-- The timed run of the machine for the default `encoding.encode default` from the initial
    configuration on the code of `value` to the halting configuration with output `encoding.encode
    (getD default value)`. -/
def getD_evalsInTime
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (value : Option α) :
    StateTransition.EvalsToInTime
      (machine (encoding.encode default)).step
      (Turing.initList
        (machine (encoding.encode default))
        ((optionBitEncoding encoding).encode value))
      (some
        (Turing.haltList
          (machine (encoding.encode default))
          (encoding.encode (getD default value))))
      (match value with
        | none => encoding.size default + 2
        | some present =>
            2 * encoding.size present + 3) := by
  cases value with
  | none =>
      simpa [optionBitEncoding, getD,
        BitEncoding.size] using
        defaultNone_evalsInTime
          (encoding.encode default)
  | some present =>
      simpa [optionBitEncoding, getD,
        BitEncoding.size] using
        defaultSome_evalsInTime
          (encoding.encode default)
          (encoding.encode present)

end SymPlGH.Complexity.TM2OptionDefault
