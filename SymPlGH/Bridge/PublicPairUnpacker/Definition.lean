module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Encoding.Product
public import SymPlGH.Complexity.TM2.Run

/-!
# Public bracketed pair to Boolean product

This finite TM2 reads a statement-alphabet pair whose first payload has no
comma symbols. It saves the two payloads separately, then writes the
self-delimiting Boolean product of their fixed-width symbol codes.
The second payload may contain arbitrarily nested brackets and commas.
-/

@[expose] public section

namespace SymPlGH.Bridge.PublicPairUnpacker

open SymPlGH.Statement
open Turing

/-- The stacks of the machine. -/
inductive Stack
  | input
  | first
  | second
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .first, .second, .output}
  complete stack := by cases stack <;> simp

/-- The alphabet of each stack. -/
abbrev stackAlphabet : Stack → Type
  | .input => Alphabet
  | .first => Alphabet
  | .second => Alphabet
  | .output => Bool

/-- The control labels of the machine. -/
inductive Label
  | start
  | first
  | second
  | skipOuterKet
  | emitSecond
  | delimiter
  | emitFirst
  deriving DecidableEq

instance : Fintype Label where
  elems := {.start, .first, .second, .skipOuterKet,
    .emitSecond, .delimiter, .emitFirst}
  complete label := by cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Alphabet

/-- Push the code of the buffered symbol to the output. -/
def pushCode
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .output
    (fun state => AlphabetMachine.thirdBit (state.getD .blank))
    (.push .output
      (fun state => AlphabetMachine.secondBit (state.getD .blank))
      (.push .output
        (fun state => AlphabetMachine.firstBit (state.getD .blank))
        next))

/-- Push the framed code of the buffered symbol to the output. -/
def pushFramedCode
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .output
    (fun state => AlphabetMachine.thirdBit (state.getD .blank))
    (.push .output (fun _ => false)
      (.push .output
        (fun state => AlphabetMachine.secondBit (state.getD .blank))
        (.push .output (fun _ => false)
          (.push .output
            (fun state => AlphabetMachine.firstBit (state.getD .blank))
            (.push .output (fun _ => false) next)))))

/-- The finite TM2 machine of this file. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Alphabet)
  Λ := Label
  main := .start
  σ := State
  initialState := none
  m
    | .start =>
        .pop .input (fun _ symbol => symbol)
          (.goto fun _ => .first)
    | .first =>
        .pop .input (fun _ symbol => symbol)
          (.branch (fun state => decide (state = some .comma))
            (.goto fun _ => .second)
            (.branch Option.isSome
              (.push .first (fun state => state.getD .blank)
                (.goto fun _ => .first))
              .halt))
    | .second =>
        .pop .input (fun _ symbol => symbol)
          (.branch Option.isSome
            (.push .second (fun state => state.getD .blank)
              (.goto fun _ => .second))
            (.goto fun _ => .skipOuterKet))
    | .skipOuterKet =>
        .pop .second (fun _ symbol => symbol)
          (.goto fun _ => .emitSecond)
    | .emitSecond =>
        .pop .second (fun _ symbol => symbol)
          (.branch Option.isSome
            (pushCode (.goto fun _ => .emitSecond))
            (.goto fun _ => .delimiter))
    | .delimiter =>
        .push .output (fun _ => true)
          (.goto fun _ => .emitFirst)
    | .emitFirst =>
        .pop .first (fun _ symbol => symbol)
          (.branch Option.isSome
            (pushFramedCode (.goto fun _ => .emitFirst))
            .halt)

/-- The stack contents given by the listed words. -/
def wordStacks
    (input first second : List Alphabet) (output : List Bool) :
    ∀ stack : Stack, List (stackAlphabet stack)
  | .input => input
  | .first => first
  | .second => second
  | .output => output

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input first second : List Alphabet) (output : List Bool) :
    machine.Cfg :=
  ⟨label, state, wordStacks input first second output⟩

/-- Replacing the input stack of an unpacker configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement first second : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input first second output)
      .input replacement =
        wordStacks replacement first second output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Updating the first stack replaces the first word. -/
@[simp] theorem wordStacks_update_first
    (input first replacement second : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input first second output)
      .first replacement =
        wordStacks input replacement second output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Updating the second stack replaces the second word. -/
@[simp] theorem wordStacks_update_second
    (input first second replacement : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input first second output)
      .second replacement =
        wordStacks input first replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of an unpacker configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input first second : List Alphabet)
    (output replacement : List Bool) :
    Function.update (wordStacks input first second output)
      .output replacement =
        wordStacks input first second replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The unpacker starts in the start phase with the word on the input stack. -/
theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .start none word [] [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

end SymPlGH.Bridge.PublicPairUnpacker
