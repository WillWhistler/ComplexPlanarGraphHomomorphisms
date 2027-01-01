module

public import SymPlGH.Problem.BooleanAnswerCodec

/-!
# Finite machine for the certificate-verifier pair code

The PlanarHom input code is a Boolean frame around the first word,
followed by the second word. The public verifier uses a `Γ′` pair.
This finite TM2 transduces the first code into the second, retaining
the two component words exactly.
-/

@[expose] public section

namespace PlanarCounting.Statement.VerifierPairCodec

open Turing

/-- The stacks of the machine. -/
inductive Stack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

/-- The control labels of the machine. -/
inductive Label
  | start
  | firstMarker
  | firstBit
  | secondBits
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.start, .firstMarker, .firstBit, .secondBits, .emit}
  complete label := by
    cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Alphabet

/-- The finite TM2 machine of this file. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ
    | .input => Bool
    | .reverse => Alphabet
    | .output => Alphabet
  Λ := Label
  main := .start
  σ := State
  initialState := none
  m
    | .start =>
        .push .reverse (fun _ => .bra)
          (.goto fun _ => .firstMarker)
    | .firstMarker =>
        .pop .input (fun _ value => value.map .bit)
          (.branch (· = some (.bit true))
            (.goto fun _ => .firstBit)
            (.push .reverse (fun _ => .comma)
              (.goto fun _ => .secondBits)))
    | .firstBit =>
        .pop .input (fun _ value => value.map .bit)
          (.push .reverse (fun value => value.getD .bra)
            (.goto fun _ => .firstMarker))
    | .secondBits =>
        .pop .input (fun _ value => value.map .bit)
          (.branch Option.isSome
            (.push .reverse (fun value => value.getD .bra)
              (.goto fun _ => .secondBits))
            (.push .reverse (fun _ => .ket)
              (.goto fun _ => .emit)))
    | .emit =>
        .pop .reverse (fun _ symbol => symbol)
          (.branch Option.isSome
            (.push .output (fun symbol => symbol.getD .bra)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- The stack contents given by the listed words. -/
def wordStacks (input : List Bool)
    (reverse output : List Alphabet) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

/-- Replacing the input stack of a codec configuration gives the configuration with the new input. -/
@[simp] theorem wordStacks_update_input
    (input replacement : List Bool)
    (reverse output : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .input replacement =
        wordStacks replacement reverse output := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Replacing the reverse stack of the word stacks gives the word stacks with the new reverse word. -/
@[simp] theorem wordStacks_update_reverse
    (input : List Bool)
    (reverse replacement output : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .reverse replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Replacing the output stack of a codec configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input : List Bool)
    (reverse output replacement : List Alphabet) :
    Function.update (wordStacks input reverse output)
      .output replacement =
        wordStacks input reverse replacement := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.Cfg where
  l := some label
  var := state
  stk := wordStacks input reverse output

/-- The start step pushes the opening bracket onto the reverse stack and moves to the first marker
    state, keeping the input. -/
theorem step_start (state : State)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.step (cfg .start state input reverse output) =
      some (cfg .firstMarker state input (.bra :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- Reading a true marker bit in the first word moves the machine to read the next first-word bit. -/
theorem step_firstMarker_true (state : State)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.step (cfg .firstMarker state
      (true :: input) reverse output) =
      some (cfg .firstBit (some (.bit true))
        input reverse output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- Reading a first-word bit pushes it onto the reverse stack and returns to the marker state. -/
theorem step_firstBit (state : State) (bit : Bool)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.step (cfg .firstBit state
      (bit :: input) reverse output) =
      some (cfg .firstMarker (some (.bit bit))
        input (.bit bit :: reverse) output) := by
  cases bit <;>
    simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, machine, cfg, wordStacks] <;>
    rfl

/-- Reading a false marker bit ends the first word, pushes a comma and moves to the second word. -/
theorem step_firstMarker_false (state : State)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.step (cfg .firstMarker state
      (false :: input) reverse output) =
      some (cfg .secondBits (some (.bit false))
        input (.comma :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- Reading a second-word bit pushes it onto the reverse stack. -/
theorem step_secondBits_cons (state : State) (bit : Bool)
    (input : List Bool) (reverse output : List Alphabet) :
    machine.step (cfg .secondBits state
      (bit :: input) reverse output) =
      some (cfg .secondBits (some (.bit bit))
        input (.bit bit :: reverse) output) := by
  cases bit <;>
    simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, machine, cfg, wordStacks] <;>
    rfl

/-- At the end of the input the machine pushes the closing bracket and starts emitting. -/
theorem step_secondBits_nil (state : State)
    (reverse output : List Alphabet) :
    machine.step (cfg .secondBits state [] reverse output) =
      some (cfg .emit none [] (.ket :: reverse) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, machine, cfg, wordStacks]
  rfl

/-- In the emit phase, the codec moves the top reversed symbol to the output. -/
theorem step_emit_cons (state : State) (symbol : Alphabet)
    (reverse output : List Alphabet) :
    machine.step (cfg .emit state []
      (symbol :: reverse) output) =
      some (cfg .emit (some symbol) []
        reverse (symbol :: output)) := by
  cases symbol <;>
    simp [Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux, machine, cfg, wordStacks] <;>
    rfl

/-- When the reversal stack is empty, the codec halts with its output. -/
theorem step_emit_nil (state : State)
    (output : List Alphabet) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    machine, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end PlanarCounting.Statement.VerifierPairCodec
