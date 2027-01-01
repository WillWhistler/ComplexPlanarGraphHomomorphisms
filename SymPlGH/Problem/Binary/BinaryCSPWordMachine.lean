module

public import SymPlGH.Problem.Binary.BinaryCSPWordSpec
public import SymPlGH.Complexity.TM2.Run

/-!
# Finite TM2 for GH-to-binary-CSP query words

The machine reads a public GH word from left to right. It pushes the
corresponding CSP word onto a reverse stack, inserting only fixed
delimiters around each unchanged endpoint word. A final pass reverses
that stack onto the output. The exact run and cost proof are separate.
-/

@[expose] public section

namespace SymPlGH.GHStatement.GHBinaryCSPWordMachine

open Turing
open PlanarCounting.Statement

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
  | topBra
  | header
  | listBra
  | edgeOrEnd
  | edgeBra
  | firstBits
  | secondBits
  | outerKet
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.topBra, .header, .listBra, .edgeOrEnd,
    .edgeBra, .firstBits, .secondBits, .outerKet, .emit}
  complete label := by
    cases label <;> simp

/-- The local state of the machine. -/
abbrev State := Option Alphabet

/-- The input is consumed in forward order; the reverse stack stores the
output word backwards until the final emission phase. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Alphabet
  Λ := Label
  main := .topBra
  σ := State
  initialState := none
  m
    | .topBra =>
        .pop .input (fun _ symbol => symbol)
          (.push .reverse (fun _ => .bra)
            (.goto fun _ => .header))
    | .header =>
        .pop .input (fun _ symbol => symbol)
          (.branch (· = some .comma)
            (.push .reverse (fun _ => .comma)
              (.goto fun _ => .listBra))
            (.push .reverse (fun state => state.getD .bra)
              (.goto fun _ => .header)))
    | .listBra =>
        .pop .input (fun _ symbol => symbol)
          (.push .reverse (fun _ => .bra)
            (.goto fun _ => .edgeOrEnd))
    | .edgeOrEnd =>
        .pop .input (fun _ symbol => symbol)
          (.branch (· = some .comma)
            (.push .reverse (fun _ => .comma)
              (.goto fun _ => .edgeBra))
            (.push .reverse (fun _ => .ket)
              (.goto fun _ => .outerKet)))
    | .edgeBra =>
        .pop .input (fun _ symbol => symbol)
          (.push .reverse (fun _ => .bra)
            (.push .reverse (fun _ => .comma)
              (.push .reverse (fun _ => .bra)
                (.push .reverse (fun _ => .comma)
                  (.goto fun _ => .firstBits)))))
    | .firstBits =>
        .pop .input (fun _ symbol => symbol)
          (.branch (· = some .comma)
            (.push .reverse (fun _ => .ket)
              (.push .reverse (fun _ => .comma)
                (.goto fun _ => .secondBits)))
            (.push .reverse (fun state => state.getD .bra)
              (.goto fun _ => .firstBits)))
    | .secondBits =>
        .pop .input (fun _ symbol => symbol)
          (.branch (· = some .ket)
            (.push .reverse (fun _ => .ket)
              (.push .reverse (fun _ => .ket)
                (.push .reverse (fun _ => .ket)
                  (.goto fun _ => .edgeOrEnd))))
            (.push .reverse (fun state => state.getD .bra)
              (.goto fun _ => .secondBits)))
    | .outerKet =>
        .pop .input (fun _ symbol => symbol)
          (.push .reverse (fun _ => .ket)
            (.goto fun _ => .emit))
    | .emit =>
        .pop .reverse (fun _ symbol => symbol)
          (.branch Option.isSome
            (.push .output (fun state => state.getD .bra)
              (.goto fun _ => .emit))
            (.load (fun _ => none) .halt))

/-- Expose the three physical stacks in a single machine configuration. -/
def wordStacks (input reverse output : List Alphabet) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .reverse => reverse
  | .output => output

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input reverse output : List Alphabet) : machine.Cfg where
  l := some label
  var := state
  stk := wordStacks input reverse output

end SymPlGH.GHStatement.GHBinaryCSPWordMachine
