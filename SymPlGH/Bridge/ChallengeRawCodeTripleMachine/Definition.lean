module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine
public import SymPlGH.Encoding.Product
public import SymPlGH.Complexity.TM2.Run

/-!
# Three-field statement raw-code assembler

The input contains three already bitized statement words in a nested
Boolean product: edge count, left row list, and right row list. This finite
machine removes the two product frames and inserts the raw-code outer
brackets and two commas. The output is the three-bit representation of the
exact challenge raw-code word.
-/

@[expose] public section

namespace SymPlGH.Bridge.RawCodeTripleMachine

open SymPlGH.Statement
open Turing

/-- The stacks of the machine. -/
inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

/-- The alphabet of each stack. -/
abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .scratch => Bool
  | .output => Bool

/-- The control labels of the machine. -/
inductive Label
  | initialise
  | first
  | second
  | third
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .first, .second, .third, .emit}
  complete label := by cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Bool

/-- Push one statement-symbol code in reverse onto scratch. -/
def pushCode (symbol : Alphabet)
    (next : Turing.TM2.Stmt stackAlphabet Label State) :
    Turing.TM2.Stmt stackAlphabet Label State :=
  .push .scratch (fun _ => AlphabetMachine.firstBit symbol)
    (.push .scratch (fun _ => AlphabetMachine.secondBit symbol)
      (.push .scratch (fun _ => AlphabetMachine.thirdBit symbol)
        next))

/-- The finite TM2 machine of this file. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Λ := Label
  main := .initialise
  σ := State
  initialState := none
  m
    | .initialise =>
        pushCode .bra (.goto fun _ => .first)
    | .first =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.branch (fun state => decide (state = some false))
              (.pop .input (fun _ bit => bit)
                (.push .scratch (fun state => state.getD false)
                  (.goto fun _ => .first)))
              (pushCode .comma (.goto fun _ => .second)))
            .halt)
    | .second =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.branch (fun state => decide (state = some false))
              (.pop .input (fun _ bit => bit)
                (.push .scratch (fun state => state.getD false)
                  (.goto fun _ => .second)))
              (pushCode .comma (.goto fun _ => .third)))
            .halt)
    | .third =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD false)
              (.goto fun _ => .third))
            (pushCode .ket (.goto fun _ => .emit)))
    | .emit =>
        .pop .scratch (fun _ bit => bit)
          (.branch Option.isSome
            (.push .output (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- The stack contents given by the listed words. -/
def wordStacks (input scratch output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input scratch output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Replacing the input stack of an assembler configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Bool) :
    Function.update (wordStacks input scratch output) .input replacement =
      wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of an assembler configuration gives the configuration with the new
    scratch. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Bool) :
    Function.update (wordStacks input scratch output) .scratch replacement =
      wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of an assembler configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Bool) :
    Function.update (wordStacks input scratch output) .output replacement =
      wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

end SymPlGH.Bridge.RawCodeTripleMachine
