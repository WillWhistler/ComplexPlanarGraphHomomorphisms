module

public import SymPlGH.Problem.Planar.PlanarBinaryCSPSelectiveNormalization
public import SymPlGH.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# Costed selective bracket normalization

The first pass remembers the preceding source symbol and reverses the
normalized output onto scratch. The second pass restores its order. A
separator followed by an existing opening bracket is copied unchanged;
otherwise the next symbol receives an inserted opening bracket.
-/

@[expose] public section

namespace BinaryPlanarCSP.SelectiveNormalizationMachine

open PlanarCounting.Statement
open BinaryPlanarCSP.Statement
open SymPlGH.Complexity.TM2Run
open Turing

/-- The stacks of the machine. -/
inductive Stack | input | scratch | output deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

/-- The control labels of the machine. -/
inductive Label | scan | emit deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Alphabet × Option Alphabet

/-- The finite TM2 machine of this file. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := fun _ => Alphabet
  Γk₀Fin := inferInstance
  Λ := Label
  main := .scan
  σ := State
  initialState := (none, none)
  m
    | .scan =>
        .pop .input (fun state value => (state.2, value))
          (.branch (fun state => state.2.isSome)
            (.branch
              (fun state => state.1 = some .comma ∧
                state.2.getD default ≠ .bra)
              (.push .scratch (fun _ => .bra)
                (.push .scratch
                  (fun state => state.2.getD default)
                  (.goto fun _ => .scan)))
              (.push .scratch
                (fun state => state.2.getD default)
                (.goto fun _ => .scan)))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ value => (none, value))
          (.branch (fun state => state.2.isSome)
            (.push .output (fun state => state.2.getD default)
              (.goto fun _ => .emit))
            .halt)

/-- The stack contents given by the listed words. -/
def wordStacks (input scratch output : List Alphabet) :
    ∀ _stack : Stack, List Alphabet
  | .input => input
  | .scratch => scratch
  | .output => output

/-- The input stack of the normalizer configuration holds the input word. -/
@[simp] theorem wordStacks_input (input scratch output : List Alphabet) :
    wordStacks input scratch output .input = input := rfl

/-- The scratch stack of the normalizer configuration holds the scratch word. -/
@[simp] theorem wordStacks_scratch (input scratch output : List Alphabet) :
    wordStacks input scratch output .scratch = scratch := rfl

/-- The output stack of the normalizer configuration holds the output word. -/
@[simp] theorem wordStacks_output (input scratch output : List Alphabet) :
    wordStacks input scratch output .output = output := rfl

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input scratch output : List Alphabet) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Replacing the input stack of a normalizer configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .input replacement = wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a normalizer configuration gives the configuration with the new
    scratch. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .scratch replacement = wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a normalizer configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .output replacement = wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The normalizer starts in the scan phase with the word on the input stack. -/
theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .scan (none, none) word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- In the scan phase, the normalizer reads the next input symbol, pushes the symbols selectively
    inserted before it onto the scratch stack, and shifts it into its two-symbol state. -/
theorem step_scan_cons (state : State)
    (symbol : Alphabet) (remaining scratch output : List Alphabet) :
    machine.step (cfg .scan state (symbol :: remaining) scratch output) =
    some (cfg .scan (state.2, some symbol) remaining
      ((selectiveInsertedSymbol state.2 symbol).reverse ++ scratch)
      output) := by
  by_cases h : state.2 = some .comma ∧ symbol ≠ .bra
  · simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, cfg, selectiveInsertedSymbol, h]
    rfl
  · simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, cfg, selectiveInsertedSymbol, h]
    rfl

/-- When the input is exhausted, the normalizer moves to the emit phase. -/
theorem step_scan_nil (state : State)
    (scratch output : List Alphabet) :
    machine.step (cfg .scan state [] scratch output) =
    some (cfg .emit (state.2, none) [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- In the emit phase, the normalizer moves the top scratch symbol to the output. -/
theorem step_emit_cons (state : State)
    (symbol : Alphabet) (remaining output : List Alphabet) :
    machine.step (cfg .emit state [] (symbol :: remaining) output) =
    some (cfg .emit (none, some symbol) [] remaining
      (symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the scratch stack is empty, the normalizer halts with its output. -/
theorem step_emit_nil (state : State)
    (output : List Alphabet) :
    machine.step (cfg .emit state [] [] output) =
    some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The first pass reverses the selectively normalized word. -/
def scan_evalsInTime (state : State)
    (input scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state input scratch output)
      (some (cfg .emit
        (lastSymbolFrom state.2 input, none) []
        ((selectiveNormalizeFrom state.2 input).reverse ++ scratch)
        output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa [selectiveNormalizeFrom, lastSymbolFrom] using
        (evalsToInTimeOne machine.step
          (step_scan_nil state scratch output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state (symbol :: remaining) scratch output)
            (some (cfg .scan (state.2, some symbol) remaining
              ((selectiveInsertedSymbol state.2 symbol).reverse ++
                scratch) output)) 1 :=
        evalsToInTimeOne machine.step
          (step_scan_cons state symbol remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (remaining.length + 1)
          (cfg .scan state (symbol :: remaining) scratch output)
          (cfg .scan (state.2, some symbol) remaining
            ((selectiveInsertedSymbol state.2 symbol).reverse ++
              scratch) output)
          (some (cfg .emit
            (lastSymbolFrom (some symbol) remaining, none) []
            ((selectiveNormalizeFrom (some symbol) remaining).reverse ++
              ((selectiveInsertedSymbol state.2 symbol).reverse ++
                scratch)) output))
          firstStep
          (ih (state.2, some symbol)
            ((selectiveInsertedSymbol state.2 symbol).reverse ++
              scratch))
      convert complete using 1 <;>
        simp [selectiveNormalizeFrom, lastSymbolFrom,
          List.reverse_append, List.append_assoc]

/-- The second pass restores the normalized word. -/
def emit_evalsInTime (state : State)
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
            (some (cfg .emit (none, some symbol) [] remaining
              (symbol :: output))) 1 :=
        evalsToInTimeOne machine.step
          (step_emit_cons state symbol remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          1 (remaining.length + 1)
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .emit (none, some symbol) [] remaining
            (symbol :: output))
          (some (Turing.haltList machine
            (remaining.reverse ++ symbol :: output)))
          firstStep (ih (none, some symbol) (symbol :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Selective normalization replaces each symbol by at most two symbols. -/
theorem insertedSymbol_length_le_two
    (previous : Option Alphabet) (symbol : Alphabet) :
    (selectiveInsertedSymbol previous symbol).length ≤ 2 := by
  unfold selectiveInsertedSymbol
  split <;> simp

/-- Selective normalization at most doubles the length of a word. -/
theorem normalized_length_le (previous : Option Alphabet)
    (word : List Alphabet) :
    (selectiveNormalizeFrom previous word).length ≤
      2 * word.length := by
  induction word generalizing previous with
  | nil => simp [selectiveNormalizeFrom]
  | cons symbol remaining ih =>
      simp only [selectiveNormalizeFrom,
        List.length_append, List.length_cons]
      have h := insertedSymbol_length_le_two previous symbol
      have htail := ih (some symbol)
      omega

/-- The timed run of the machine from the initial configuration on `word` to the halting
    configuration with output `selectiveNormalize word`, within `word.length + (selectiveNormalize
    word).length + 2` steps. -/
def normalize_evalsInTime (word : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine (selectiveNormalize word)))
      (word.length + (selectiveNormalize word).length + 2) := by
  have scan := scan_evalsInTime (none, none) word [] []
  have emit := emit_evalsInTime
    (lastSymbolFrom none word, none)
    (selectiveNormalize word).reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      (word.length + 1)
      ((selectiveNormalize word).reverse.length + 1)
      (cfg .scan (none, none) word [] [])
      (cfg .emit (lastSymbolFrom none word, none) []
        (selectiveNormalize word).reverse [])
      (some (Turing.haltList machine
        ((selectiveNormalize word).reverse.reverse ++ [])))
      (by simpa [selectiveNormalize] using scan) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg]; omega

/-- The two-pass finite machine has a uniform linear time bound. -/
noncomputable def selectiveNormalizePolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Alphabet → List Alphabet)
      (id : List Alphabet → List Alphabet)
      selectiveNormalize where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 2 + Polynomial.C 3 * Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    have hrun := normalize_evalsInTime word
    have hlength : (selectiveNormalize word).length ≤
        2 * word.length := by
      simpa [selectiveNormalize] using normalized_length_le none word
    simpa [selectiveNormalize] using
      (EvalsToInTime.mono hrun
        (secondBound := 2 + 3 * word.length) (by
          omega))

end BinaryPlanarCSP.SelectiveNormalizationMachine
