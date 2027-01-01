module

public import SymPlGH.Complexity.TM2.Run
public import SymPlGH.Complexity.BitModel

/-!
# Linear finite-state scan

A deterministic transition on fixed finite symbols and states is executed by
an explicit two-stack TM2. The standard polynomial-time witness is valid on
every input word, including words outside any intended grammar.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2DFA

open Turing
open SymPlGH.Complexity.TM2Run

variable {Symbol State : Type} [Fintype Symbol] [Fintype State]

/-- The stacks of the scan: input and output. -/
inductive Stack
  | input
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by cases stack <;> simp

/-- The input stack holds symbols and the output stack holds bits. -/
abbrev stackAlphabet (Symbol : Type) : Stack → Type
  | .input => Symbol
  | .output => Bool

/-- The control labels of the scan. -/
inductive Label
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by cases label <;> simp

/-- The local state of the scan: a DFA state and an optional buffered symbol. -/
abbrev Control (Symbol State : Type) := State × Option Symbol

/-- The TM2 machine running a finite automaton over its input. -/
abbrev machine (transition : State → Symbol → State)
    (start : State) (accept : State → Bool) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet Symbol
  Γk₀Fin := inferInstanceAs (Fintype Symbol)
  Λ := Label
  main := .scan
  σ := Control Symbol State
  initialState := (start, none)
  m
    | .scan =>
        .pop .input
          (fun state symbol =>
            (match symbol with
             | some value => transition state.1 value
             | none => state.1, symbol))
          (.branch (fun state => state.2.isSome)
            (.goto fun _ => .scan)
            (.goto fun _ => .emit))
    | .emit =>
        .push .output (fun state => accept state.1)
          (.pop .input (fun _ _ => (start, none)) .halt)

/-- The stack contents given by an input word and an output word. -/
def wordStacks (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (input : List Symbol) (output : List Bool) :
    ∀ stack : Stack,
      List ((machine (State := State) transition start accept).Γ stack)
  | .input => input
  | .output => output

/-- The configuration with a given label, control and stack contents. -/
def cfg (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (label : Label) (control : Control Symbol State)
    (input : List Symbol) (output : List Bool) :
    (machine transition start accept).Cfg :=
  ⟨label, control, wordStacks transition start accept input output⟩

/-- Replacing the input stack of a scan configuration replaces the input argument. -/
@[simp] theorem wordStacks_update_input
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (input replacement : List Symbol) (output : List Bool) :
    Function.update (wordStacks transition start accept input output)
      .input replacement =
      wordStacks transition start accept replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a scan configuration replaces the output argument. -/
@[simp] theorem wordStacks_update_output
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (input : List Symbol) (output replacement : List Bool) :
    Function.update (wordStacks transition start accept input output)
      .output replacement =
      wordStacks transition start accept input replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The scan reads one symbol and applies the transition function to the state. -/
theorem step_scan_cons
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (state : State) (last : Option Symbol)
    (symbol : Symbol) (rest : List Symbol)
    (output : List Bool) :
    (machine transition start accept).step
      (cfg transition start accept .scan (state, last)
        (symbol :: rest) output) =
      some (cfg transition start accept .scan
        (transition state symbol, some symbol) rest output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- When the input is exhausted, the scan ends and the acceptance bit is emitted. -/
theorem step_scan_nil
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (state : State) (last : Option Symbol)
    (output : List Bool) :
    (machine transition start accept).step
      (cfg transition start accept .scan (state, last) [] output) =
      some (cfg transition start accept .emit
        (state, none) [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- The emit step writes the acceptance bit of the final state and halts. -/
theorem step_emit
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (state : State) (last : Option Symbol)
    (output : List Bool) :
    (machine transition start accept).step
      (cfg transition start accept .emit (state, last) [] output) =
      some (Turing.haltList (machine transition start accept)
        (accept state :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, Turing.haltList]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The state of the automaton after reading a word from `state`. -/
def evalFrom (transition : State → Symbol → State)
    (state : State) (word : List Symbol) : State :=
  word.foldl transition state

/-- The timed run of the machine through its `scan` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def scan_evalsInTime
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (state : State) (last : Option Symbol)
    (word : List Symbol) (output : List Bool) :
    StateTransition.EvalsToInTime
      (machine transition start accept).step
      (cfg transition start accept .scan
        (state, last) word output)
      (some (cfg transition start accept .emit
        (evalFrom transition state word, none) [] output))
      (word.length + 1) := by
  induction word generalizing state last with
  | nil =>
      simpa [evalFrom] using evalsToInTimeOne
        (machine transition start accept).step
        (step_scan_nil transition start accept state last output)
  | cons symbol rest ih =>
      have firstStep := evalsToInTimeOne
        (machine transition start accept).step
        (step_scan_cons transition start accept
          state last symbol rest output)
      have tailRun := ih (transition state symbol) (some symbol)
      have run := StateTransition.EvalsToInTime.trans
        (machine transition start accept).step
        1 (rest.length + 1)
        (cfg transition start accept .scan
          (state, last) (symbol :: rest) output)
        (cfg transition start accept .scan
          (transition state symbol, some symbol) rest output)
        (some (cfg transition start accept .emit
          (evalFrom transition (transition state symbol) rest,
            none) [] output))
        firstStep tailRun
      simpa [evalFrom] using run

/-- The initial configuration on a word starts the scan in the start state. -/
theorem initList_eq_cfg
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (word : List Symbol) :
    Turing.initList (machine transition start accept) word =
      cfg transition start accept .scan (start, none) word [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The timed run of the scan on a word: it halts with the acceptance bit in time linear in the
    word. -/
def evalsInTime
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool)
    (word : List Symbol) :
    StateTransition.EvalsToInTime
      (machine transition start accept).step
      (Turing.initList (machine transition start accept) word)
      (some (Turing.haltList (machine transition start accept)
        [accept (evalFrom transition start word)]))
      (word.length + 2) := by
  have scan := scan_evalsInTime transition start accept
    start none word []
  have emit := evalsToInTimeOne
    (machine transition start accept).step
    (step_emit transition start accept
      (evalFrom transition start word) none [])
  have run := StateTransition.EvalsToInTime.trans
    (machine transition start accept).step
    (word.length + 1) 1
    (cfg transition start accept .scan
      (start, none) word [])
    (cfg transition start accept .emit
      (evalFrom transition start word, none) [] [])
    (some (Turing.haltList (machine transition start accept)
      [accept (evalFrom transition start word)]))
    scan emit
  rw [initList_eq_cfg]
  convert run using 1; omega

/-- The automaton's acceptance function is computable in polynomial time. -/
noncomputable def polytimeWitness
    (transition : State → Symbol → State)
    (start : State) (accept : State → Bool) :
    Turing.TM2ComputableInPolyTime
      (id : List Symbol → List Symbol)
      (fun value : Bool => [value])
      (fun word => accept (evalFrom transition start word)) where
  tm := machine transition start accept
  inputAlphabet := Equiv.refl Symbol
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.X
  outputsFun word := by
    have hbound : word.length + 2 ≤
        (Polynomial.C 2 + Polynomial.X).eval word.length := by
      simp [Polynomial.eval_add, Polynomial.eval_X]
      omega
    simpa [Turing.TM2OutputsInTime] using
      EvalsToInTime.mono
        (evalsInTime transition start accept word) hbound

end SymPlGH.Complexity.TM2DFA
