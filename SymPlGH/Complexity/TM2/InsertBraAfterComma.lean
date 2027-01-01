module

public import SymPlGH.Complexity.TM2.Run
public import SymPlGH.Statement.PlanarCountingCore
public import Mathlib.Tactic

/-!
# Inserting an opening bracket after a separator

The public binary CSP variable word ends in a closing bracket but has no
opening bracket. This fixed-symbol transducer wraps each variable entry in
its enclosing list by inserting an opening bracket after the entry separator.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2InsertBraAfterComma

open SymPlGH.Complexity.TM2Run
open PlanarCounting.Statement
open Turing

/-- Replace a comma by a comma followed by an opening bracket. -/
def expand (symbol : Alphabet) : List Alphabet :=
  if symbol = .comma then [.comma, .bra] else [symbol]

/-- Insert an opening bracket after every comma of a word. -/
def insertBraAfterComma (word : List Alphabet) : List Alphabet :=
  word.flatMap expand

/-- The stacks of the machine: input, scratch and output. -/
inductive Stack | input | scratch | output deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

/-- The control labels of the machine. -/
inductive Label | scan | emit deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by cases label <;> simp

/-- The TM2 machine inserting an opening bracket after every comma. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Alphabet
  Γk₀Fin := inferInstance
  Λ := Label
  main := .scan
  σ := Option Alphabet
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD default)
              (.branch (fun state => state.getD default = .comma)
                (.push .scratch (fun _ => .bra)
                  (.goto fun _ => .scan))
                (.goto fun _ => .scan)))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ value => value)
          (.branch Option.isSome
            (.push .output (fun state => state.getD default)
              (.goto fun _ => .emit))
            .halt)

/-- The stack contents given by three words. -/
def wordStacks (input scratch output : List Alphabet) :
    ∀ _stack : Stack, List Alphabet
  | .input => input
  | .scratch => scratch
  | .output => output

/-- The input stack of a transducer configuration is its input argument. -/
@[simp] theorem wordStacks_input (input scratch output : List Alphabet) :
    wordStacks input scratch output .input = input := rfl

/-- The scratch stack of a transducer configuration is its scratch argument. -/
@[simp] theorem wordStacks_scratch (input scratch output : List Alphabet) :
    wordStacks input scratch output .scratch = scratch := rfl

/-- The output stack of a transducer configuration is its output argument. -/
@[simp] theorem wordStacks_output (input scratch output : List Alphabet) :
    wordStacks input scratch output .output = output := rfl

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : Option Alphabet)
    (input scratch output : List Alphabet) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Replacing the input stack of a transducer configuration replaces the input argument. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .input replacement = wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a transducer configuration replaces the scratch argument. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .scratch replacement = wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a transducer configuration replaces the output argument. -/
@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .output replacement = wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The initial configuration on a word starts the scan with that word on the input stack. -/
theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word = cfg .scan none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The scan reads one symbol and pushes its expansion, reversed, onto the scratch stack. -/
theorem step_scan_cons (state : Option Alphabet)
    (symbol : Alphabet) (remaining scratch output : List Alphabet) :
    machine.step (cfg .scan state (symbol :: remaining) scratch output) =
    some (cfg .scan (some symbol) remaining
      ((expand symbol).reverse ++ scratch) output) := by
  by_cases h : symbol = .comma
  · subst symbol
    simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, cfg, expand]
    rfl
  · simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, cfg, expand, h]
    rfl

/-- When the input is exhausted, the scan ends and emission begins. -/
theorem step_scan_nil (state : Option Alphabet)
    (scratch output : List Alphabet) :
    machine.step (cfg .scan state [] scratch output) =
    some (cfg .emit none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- The machine moves one scratch symbol to the output. -/
theorem step_emit_cons (state : Option Alphabet)
    (symbol : Alphabet) (remaining output : List Alphabet) :
    machine.step (cfg .emit state [] (symbol :: remaining) output) =
    some (cfg .emit (some symbol) [] remaining (symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the scratch stack is empty, the machine halts with the output. -/
theorem step_emit_nil (state : Option Alphabet)
    (output : List Alphabet) :
    machine.step (cfg .emit state [] [] output) =
    some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The first pass places the reversed expanded word on scratch. -/
def scan_evalsInTime (state : Option Alphabet)
    (input scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state input scratch output)
      (some (cfg .emit none []
        ((insertBraAfterComma input).reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa [insertBraAfterComma] using
        (evalsToInTimeOne machine.step
          (step_scan_nil state scratch output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state (symbol :: remaining) scratch output)
            (some (cfg .scan (some symbol) remaining
              ((expand symbol).reverse ++ scratch) output)) 1 :=
        evalsToInTimeOne machine.step
          (step_scan_cons state symbol remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (remaining.length + 1)
          (cfg .scan state (symbol :: remaining) scratch output)
          (cfg .scan (some symbol) remaining
            ((expand symbol).reverse ++ scratch) output)
          (some (cfg .emit none []
            ((insertBraAfterComma remaining).reverse ++
              ((expand symbol).reverse ++ scratch)) output))
          firstStep (ih (some symbol) ((expand symbol).reverse ++ scratch))
      convert complete using 1 <;>
        simp [insertBraAfterComma, List.reverse_append,
          List.append_assoc]

/-- The second pass restores the expanded word. -/
def emit_evalsInTime (state : Option Alphabet)
    (scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine (scratch.reverse ++ output)))
      (scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_emit_nil state output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (symbol :: remaining) output)
            (some (cfg .emit (some symbol) [] remaining
              (symbol :: output))) 1 :=
        evalsToInTimeOne machine.step
          (step_emit_cons state symbol remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (remaining.length + 1)
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .emit (some symbol) [] remaining
            (symbol :: output))
          (some (Turing.haltList machine
            (remaining.reverse ++ symbol :: output)))
          firstStep (ih (some symbol) (symbol :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Every symbol expands to at most two symbols. -/
theorem length_expand_le_two (symbol : Alphabet) :
    (expand symbol).length ≤ 2 := by
  by_cases h : symbol = .comma <;> simp [expand, h]

/-- Inserting an opening bracket after every separator at most doubles the length of the word. -/
theorem length_insertBraAfterComma_le (word : List Alphabet) :
    (insertBraAfterComma word).length ≤ 2 * word.length := by
  induction word with
  | nil => simp [insertBraAfterComma]
  | cons symbol remaining ih =>
      simp only [insertBraAfterComma, List.flatMap_cons,
        List.length_append, List.length_cons] at ih ⊢
      have h := length_expand_le_two symbol
      omega

/-- The timed run of the machine from the initial configuration on `word` to the halting
    configuration with output `insertBraAfterComma word`, within `word.length +
    (insertBraAfterComma word).length + 2` steps. -/
def insertBraAfterComma_evalsInTime (word : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine (insertBraAfterComma word)))
      (word.length + (insertBraAfterComma word).length + 2) := by
  have scan := scan_evalsInTime none word [] []
  have emit := emit_evalsInTime none
    (insertBraAfterComma word).reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      (word.length + 1)
      ((insertBraAfterComma word).reverse.length + 1)
      (cfg .scan none word [] [])
      (cfg .emit none [] (insertBraAfterComma word).reverse [])
      (some (Turing.haltList machine
        ((insertBraAfterComma word).reverse.reverse ++ [])))
      (by simpa using scan) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg]; omega

/-- A fixed polynomial bound for the two-pass symbol expansion. -/
noncomputable def insertBraAfterCommaPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Alphabet → List Alphabet)
      (id : List Alphabet → List Alphabet)
      insertBraAfterComma where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 2 + Polynomial.C 3 * Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    have hrun := insertBraAfterComma_evalsInTime word
    have hlength := length_insertBraAfterComma_le word
    simpa using
      (EvalsToInTime.mono hrun
        (secondBound := 2 + 3 * word.length) (by omega))

end SymPlGH.Complexity.TM2InsertBraAfterComma
