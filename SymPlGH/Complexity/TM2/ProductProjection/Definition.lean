module

public import SymPlGH.Complexity.BitModel
public import SymPlGH.Complexity.TM2.Run
public import SymPlGH.Encoding.Product

/-!
# Finite machines for opaque product projections

Both machines understand only the self-delimiting frame around a product's
first component.  They never decode either payload.

* `firstMachine` saves the first payload, consumes the second, then emits the
  saved word.
* `secondMachine` discards the first frame and copies the remaining raw word.

The semantic encodings and finite layouts live here.  Exact runs, bounds,
and standard endpoints are separated below.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2ProductProjection

open Turing

/-- Canonical input encoding for both projections. -/
abbrev inputEncoding
    {First Second : Type}
    (firstEncoding : BitEncoding First)
    (secondEncoding : BitEncoding Second) :
    BitEncoding (First × Second) :=
  prodBitEncoding firstEncoding secondEncoding

/-- First projection semantics. -/
def projectFirst {First Second : Type}
    (input : First × Second) : First :=
  input.1

/-- Second projection semantics. -/
def projectSecond {First Second : Type}
    (input : First × Second) : Second :=
  input.2

/-! ## First projection -/

/-- The stacks of the first projection machine. -/
inductive FirstStack
  | input
  | firstReverse
  | output
  deriving DecidableEq

instance : Fintype FirstStack where
  elems := {.input, .firstReverse, .output}
  complete stack := by
    cases stack <;> simp

/-- The control labels of the first projection machine. -/
inductive FirstLabel
  | token
  | payload
  | clearSecond
  | emit
  deriving DecidableEq

instance : Fintype FirstLabel where
  elems := {.token, .payload, .clearSecond, .emit}
  complete label := by
    cases label <;> simp

/-- The local state of the first projection machine: an optional buffered bit. -/
abbrev FirstState := Option Bool

/-- Opaque first-projection machine. -/
abbrev firstMachine : Turing.FinTM2 where
  K := FirstStack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := FirstLabel
  main := .token
  σ := FirstState
  initialState := none
  m
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .clearSecond)
              (.goto fun _ => .payload))
            .halt)
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .firstReverse
              (fun state => state.getD false)
              (.goto fun _ => .token))
            .halt)
    | .clearSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .clearSecond)
            (.goto fun _ => .emit))
    | .emit =>
        .pop .firstReverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- The stack contents of the first projection machine given by three bit words. -/
def firstStacks
    (input firstReverse output : List Bool) :
    ∀ stack : FirstStack,
      List (firstMachine.Γ stack)
  | .input => input
  | .firstReverse => firstReverse
  | .output => output

/-- The configuration of the first projection machine. -/
def firstCfg
    (label : FirstLabel)
    (state : FirstState)
    (input firstReverse output : List Bool) :
    firstMachine.Cfg where
  l := some label
  var := state
  stk := firstStacks input firstReverse output

/-! ## Second projection -/

/-- The stacks of the second projection machine. -/
inductive SecondStack
  | input
  | reverse
  | output
  deriving DecidableEq

instance : Fintype SecondStack where
  elems := {.input, .reverse, .output}
  complete stack := by
    cases stack <;> simp

/-- The control labels of the second projection machine. -/
inductive SecondLabel
  | token
  | payload
  | reverseSecond
  | emit
  deriving DecidableEq

instance : Fintype SecondLabel where
  elems := {.token, .payload, .reverseSecond, .emit}
  complete label := by
    cases label <;> simp

/-- The local state of the second projection machine: an optional buffered bit. -/
abbrev SecondState := Option Bool

/-- Opaque second-projection machine. -/
abbrev secondMachine : Turing.FinTM2 where
  K := SecondStack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := SecondLabel
  main := .token
  σ := SecondState
  initialState := none
  m
    | .token =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.branch (fun state => state.getD false)
              (.goto fun _ => .reverseSecond)
              (.goto fun _ => .payload))
            .halt)
    | .payload =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.goto fun _ => .token)
            .halt)
    | .reverseSecond =>
        .pop .input (fun _ value => value)
          (.branch Option.isSome
            (.push .reverse
              (fun state => state.getD false)
              (.goto fun _ => .reverseSecond))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .reverse (fun _ value => value)
          (.branch Option.isSome
            (.push .output
              (fun state => state.getD false)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- The stack contents of the second projection machine given by three bit words. -/
def secondStacks
    (input reverse output : List Bool) :
    ∀ stack : SecondStack,
      List (secondMachine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

/-- The configuration of the second projection machine. -/
def secondCfg
    (label : SecondLabel)
    (state : SecondState)
    (input reverse output : List Bool) :
    secondMachine.Cfg where
  l := some label
  var := state
  stk := secondStacks input reverse output

end SymPlGH.Complexity.TM2ProductProjection
