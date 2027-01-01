module

public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Bridge.Challenge.ChallengeAlphabetDecodeMachine
public import SymPlGH.Encoding.Product
public import SymPlGH.Complexity.TM2.Run

/-!
# Boolean product to bitized statement pair

The input is a product of two three-bit-coded statement words. The first
component uses the library's doubled-bit delimiter; the second is raw bits.
The machine strips the first frame, inserts the statement pair brackets and
comma, and copies the second word. It then reverses scratch onto output.
-/

@[expose] public section

namespace SymPlGH.Bridge.RecoveryPairMachine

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
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .first, .second, .emit}
  complete label := by cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Bool

/-- Prepend the reverse of one statement-symbol code to scratch. -/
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
            (.push .scratch (fun state => state.getD false)
              (.goto fun _ => .second))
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

/-- Replacing the input stack of a bitizer configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Bool) :
    Function.update (wordStacks input scratch output) .input replacement =
      wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a bitizer configuration gives the configuration with the new
    scratch. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Bool) :
    Function.update (wordStacks input scratch output) .scratch replacement =
      wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a bitizer configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Bool) :
    Function.update (wordStacks input scratch output) .output replacement =
      wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

end SymPlGH.Bridge.RecoveryPairMachine
