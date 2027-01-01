module

public import SymPlGH.Bridge.Challenge.ChallengeNesting
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Complexity.TM2.Run

/-!
# Bracketed-list to Boolean-framed-list machine

The input is the statement's bracketed list of wrapped `Γ'` words. The
machine reverses the input onto a scratch stack, then traverses its elements
from last to first. A depth stack tracks nested brackets inside an element.
Each symbol is emitted as three framed payload bits, while outer commas and
brackets become the Boolean element and finish tokens.

This module defines the machine and its configuration vocabulary. Exact
transition and run proofs live in subsequent files.
-/

@[expose] public section

namespace SymPlGH.Bridge.ListReserializer

open SymPlGH.Statement
open Turing

/-- The stacks of the machine. -/
inductive Stack
  | input
  | scratch
  | depth
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .depth, .output}
  complete stack := by
    cases stack <;> simp

/-- The alphabet of each stack. -/
abbrev stackAlphabet : Stack → Type
  | .input => Alphabet
  | .scratch => Alphabet
  | .depth => Unit
  | .output => Bool

/-- The control labels of the machine. -/
inductive Label
  | initialise
  | reverse
  | start
  | between
  | entry
  | afterEntry
  deriving DecidableEq

instance : Fintype Label where
  elems :=
    {.initialise, .reverse, .start,
      .between, .entry, .afterEntry}
  complete label := by
    cases label <;> simp

/-- Buffered symbol and a flag set by the depth-stack peek. -/
abbrev State := Option Alphabet × Bool

/-- The initial state. -/
def reset : State := (none, false)

/-- Push the two-bit end-of-list token. -/
def pushFinish
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .output (fun _ => true)
    (.push .output (fun _ => true) next)

/-- Push the two-bit element separator token. -/
def pushSeparator
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .output (fun _ => false)
    (.push .output (fun _ => true) next)

/-- Prepend one symbol's six-bit framed payload to the output stack. -/
def pushPayload
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .output
    (fun state => AlphabetMachine.thirdBit (state.1.getD .blank))
    (.push .output (fun _ => false)
      (.push .output
        (fun state => AlphabetMachine.secondBit (state.1.getD .blank))
        (.push .output (fun _ => false)
          (.push .output
            (fun state => AlphabetMachine.firstBit (state.1.getD .blank))
            (.push .output (fun _ => false) next)))))

/-- Encode one symbol's bit payload as a pure word. -/
def symbolPayload (symbol : Alphabet) : List Bool :=
  framedListPayload (encodeAlphabetSymbol symbol)

/-- The payload of an alphabet symbol is its three bits, each preceded by `false`. -/
@[simp] theorem symbolPayload_eq_bits (symbol : Alphabet) :
    symbolPayload symbol =
      [false, AlphabetMachine.firstBit symbol,
       false, AlphabetMachine.secondBit symbol,
       false, AlphabetMachine.thirdBit symbol] := by
  simp [symbolPayload, AlphabetMachine.symbolCode_eq_bits,
    framedListPayload]

/-- The complete finite program. Malformed inputs may halt early; all public
correctness claims concern the canonical encodings of wrapped words. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Alphabet)
  Λ := Label
  main := .initialise
  σ := State
  initialState := reset
  m
    | .initialise =>
        pushFinish (.goto fun _ => .reverse)
    | .reverse =>
        .pop .input (fun _ value => (value, false))
          (.branch (fun state => state.1.isSome)
            (.push .scratch
              (fun state => state.1.getD .blank)
              (.goto fun _ => .reverse))
            (.goto fun _ => .start))
    | .start =>
        .pop .scratch (fun _ value => (value, false))
          (.goto fun _ => .between)
    | .between =>
        .pop .scratch (fun _ value => (value, false))
          (.branch (fun state => decide (state.1 = some .bra))
            (.load (fun _ => reset) .halt)
            (.branch (fun state => decide (state.1 = some .ket))
              (pushSeparator
                (pushPayload
                  (.push .depth (fun _ => ())
                    (.goto fun _ => .entry))))
              .halt))
    | .entry =>
        .pop .scratch (fun _ value => (value, false))
          (.branch (fun state => decide (state.1 = some .ket))
            (pushPayload
              (.push .depth (fun _ => ())
                (.goto fun _ => .entry)))
            (.branch (fun state => decide (state.1 = some .bra))
              (pushPayload
                (.pop .depth (fun state _ => (state.1, false))
                  (.pop .depth
                    (fun state value => (state.1, value.isSome))
                    (.branch (fun state => state.2)
                      (.push .depth (fun _ => ())
                        (.goto fun _ => .entry))
                      (.goto fun _ => .afterEntry)))))
              (pushPayload (.goto fun _ => .entry))))
    | .afterEntry =>
        .pop .scratch (fun _ value => (value, false))
          (.goto fun _ => .between)

/-- Four private stacks at an audit-visible machine configuration. -/
def wordStacks (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .depth => depth
  | .output => output

/-- The input stack of the reserializer configuration holds the input word. -/
@[simp] theorem wordStacks_input
    (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    wordStacks input scratch depth output .input = input := rfl

/-- The scratch stack of the reserializer configuration holds the scratch word. -/
@[simp] theorem wordStacks_scratch
    (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    wordStacks input scratch depth output .scratch = scratch := rfl

/-- The depth stack holds the depth. -/
@[simp] theorem wordStacks_depth
    (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    wordStacks input scratch depth output .depth = depth := rfl

/-- The output stack of the reserializer configuration holds the output bits. -/
@[simp] theorem wordStacks_output
    (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    wordStacks input scratch depth output .output = output := rfl

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    machine.Cfg :=
  ⟨label, state, wordStacks input scratch depth output⟩

/-- Replacing the input stack of a reserializer configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    Function.update
      (wordStacks input scratch depth output)
      .input replacement =
        wordStacks replacement scratch depth output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a reserializer configuration gives the configuration with the
    new scratch. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement : List Alphabet)
    (depth : List Unit) (output : List Bool) :
    Function.update
      (wordStacks input scratch depth output)
      .scratch replacement =
        wordStacks input replacement depth output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Updating the depth stack replaces the depth. -/
@[simp] theorem wordStacks_update_depth
    (input scratch : List Alphabet)
    (depth replacement : List Unit) (output : List Bool) :
    Function.update
      (wordStacks input scratch depth output)
      .depth replacement =
        wordStacks input scratch replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a reserializer configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input scratch : List Alphabet)
    (depth : List Unit) (output replacement : List Bool) :
    Function.update
      (wordStacks input scratch depth output)
      .output replacement =
        wordStacks input scratch depth replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

end SymPlGH.Bridge.ListReserializer
