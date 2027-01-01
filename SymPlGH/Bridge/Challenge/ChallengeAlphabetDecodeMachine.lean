module

public import SymPlGH.Bridge.Challenge.ChallengeAlphabetMachine

/-!
# Linear input transcoder from Boolean bits to the statement alphabet

On words produced by the fixed three-bit symbol encoder, this finite TM2
reads each triple as one `Γ'` symbol and reverses the collected symbols onto
its output stack. Its correctness and time bound are proved only for encoded
words, exactly as required by `TM2ComputableInPolyTime`.
-/

@[expose] public section

namespace SymPlGH.Bridge.AlphabetDecodeMachine

open SymPlGH.Statement
open SymPlGH.Complexity.TM2Run
open Turing

/-- A total three-bit decoder. The two unused bit triples map to blank;
canonical encoded inputs do not use them. -/
def decodeThreeBits : Bool → Bool → Bool → Alphabet
  | false, false, false => .bra
  | false, false, true => .ket
  | false, true, false => .comma
  | false, true, true => .bit false
  | true, false, false => .bit true
  | true, false, true => .blank
  | _, _, _ => .blank

/-- Decoding the three bits of a symbol recovers the symbol. -/
@[simp] theorem decodeThreeBits_symbol (symbol : Alphabet) :
    decodeThreeBits
      (AlphabetMachine.firstBit symbol)
      (AlphabetMachine.secondBit symbol)
      (AlphabetMachine.thirdBit symbol) = symbol := by
  cases symbol with
  | bra => rfl
  | ket => rfl
  | comma => rfl
  | bit bit => cases bit <;> rfl
  | blank => rfl

/-- The stacks of the transcoder: input, scratch and output. -/
inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by
    cases stack <;> simp

/-- The input stack holds bits and the other stacks hold alphabet symbols. -/
abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .scratch => Alphabet
  | .output => Alphabet

/-- The control labels of the transcoder. -/
inductive Label
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by
    cases label <;> simp

/-- Three buffered input bits and one buffered output symbol. -/
abbrev State :=
  Option Bool × Option Bool × Option Bool × Option Alphabet

/-- The state holding up to three scanned bits. -/
def scanState (first second third : Option Bool) : State :=
  (first, second, third, none)

/-- The state holding a symbol to emit. -/
def emitState (symbol : Option Alphabet) : State :=
  (none, none, none, symbol)

/-- The TM2 machine decoding three-bit groups into alphabet symbols. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  Λ := Label
  main := .scan
  σ := State
  initialState := emitState none
  m
    | .scan =>
        .pop .input (fun _ value => scanState value none none)
          (.branch (fun state => state.1.isSome)
            (.pop .input
              (fun state value => scanState state.1 value none)
              (.pop .input
                (fun state value => scanState state.1 state.2.1 value)
                (.push .scratch
                  (fun state =>
                    decodeThreeBits
                      (state.1.getD false)
                      (state.2.1.getD false)
                      (state.2.2.1.getD false))
                  (.goto fun _ => .scan))))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ value => emitState value)
          (.branch (fun state => state.2.2.2.isSome)
            (.push .output
              (fun state => state.2.2.2.getD .blank)
              (.goto fun _ => .emit))
            .halt)

/-- The stack contents given by an input word, a scratch word and an output word. -/
def wordStacks (input : List Bool)
    (scratch output : List Alphabet) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

/-- The input stack of the decoder configuration holds the input word. -/
@[simp] theorem wordStacks_input
    (input : List Bool) (scratch output : List Alphabet) :
    wordStacks input scratch output .input = input := rfl

/-- The scratch stack of the decoder configuration holds the scratch word. -/
@[simp] theorem wordStacks_scratch
    (input : List Bool) (scratch output : List Alphabet) :
    wordStacks input scratch output .scratch = scratch := rfl

/-- The output stack of the decoder configuration holds the output word. -/
@[simp] theorem wordStacks_output
    (input : List Bool) (scratch output : List Alphabet) :
    wordStacks input scratch output .output = output := rfl

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input : List Bool)
    (scratch output : List Alphabet) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Replacing the input stack of a decoder configuration gives the configuration with the new
    input. -/
@[simp] theorem wordStacks_update_input
    (input replacement : List Bool)
    (scratch output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a decoder configuration gives the configuration with the new
    scratch. -/
@[simp] theorem wordStacks_update_scratch
    (input : List Bool)
    (scratch replacement output : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a decoder configuration gives the configuration with the new
    output. -/
@[simp] theorem wordStacks_update_output
    (input : List Bool)
    (scratch output replacement : List Alphabet) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The decoder starts in the scan phase with the word on the input stack and empty scratch and
    output. -/
theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .scan (emitState none) word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- Scanning an encoded symbol consumes its bits, pushes the symbol onto the scratch stack and
    records its bits in the state. -/
theorem step_scan_symbol (state : State)
    (symbol : Alphabet) (remaining : List Bool)
    (scratch output : List Alphabet) :
    machine.step
      (cfg .scan state
        (encodeAlphabetSymbol symbol ++ remaining)
        scratch output) =
      some (cfg .scan
        (scanState
          (some (AlphabetMachine.firstBit symbol))
          (some (AlphabetMachine.secondBit symbol))
          (some (AlphabetMachine.thirdBit symbol)))
        remaining (symbol :: scratch) output) := by
  rw [AlphabetMachine.symbolCode_eq_bits]
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState,
    decodeThreeBits_symbol]
  rfl

/-- When the input is exhausted, the decoder moves to the emit phase. -/
theorem step_scan_nil (state : State)
    (scratch output : List Alphabet) :
    machine.step (cfg .scan state [] scratch output) =
      some (cfg .emit (emitState none) [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, scanState, emitState]
  rfl

/-- In the emit phase, the decoder moves the top scratch symbol to the output. -/
theorem step_emit_cons (state : State)
    (symbol : Alphabet) (remaining output : List Alphabet) :
    machine.step
      (cfg .emit state [] (symbol :: remaining) output) =
      some (cfg .emit (emitState (some symbol)) [] remaining
        (symbol :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, emitState]
  rfl

/-- When the scratch stack is empty, the decoder halts with its output. -/
theorem step_emit_nil (state : State)
    (output : List Alphabet) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    cfg, emitState]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Consume one complete three-bit code per scan step. -/
def scan_evalsInTime (state : State)
    (word : List Alphabet)
    (scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state (encodeAlphabetWord word) scratch output)
      (some (cfg .emit (emitState none) []
        (word.reverse ++ scratch) output))
      (word.length + 1) := by
  induction word generalizing state scratch with
  | nil =>
      simpa [encodeAlphabetWord] using
        (evalsToInTimeOne machine.step
          (step_scan_nil state scratch output))
  | cons symbol remaining ih =>
      let nextState :=
        scanState
          (some (AlphabetMachine.firstBit symbol))
          (some (AlphabetMachine.secondBit symbol))
          (some (AlphabetMachine.thirdBit symbol))
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state
              (encodeAlphabetWord (symbol :: remaining))
              scratch output)
            (some (cfg .scan nextState
              (encodeAlphabetWord remaining)
              (symbol :: scratch) output)) 1 :=
        evalsToInTimeOne machine.step
          (by
            simpa [encodeAlphabetWord, nextState] using
              (step_scan_symbol state symbol
                (encodeAlphabetWord remaining) scratch output))
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .scan state
            (encodeAlphabetWord (symbol :: remaining))
            scratch output)
          (cfg .scan nextState
            (encodeAlphabetWord remaining)
            (symbol :: scratch) output)
          (some (cfg .emit (emitState none) []
            (remaining.reverse ++ symbol :: scratch) output))
          firstStep (ih nextState (symbol :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Emit the scratch symbols in reverse order. -/
def emit_evalsInTime (state : State)
    (scratch output : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine
        (scratch.reverse ++ output)))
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
            (some (cfg .emit (emitState (some symbol)) []
              remaining (symbol :: output))) 1 :=
        evalsToInTimeOne machine.step
          (step_emit_cons state symbol remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .emit state [] (symbol :: remaining) output)
          (cfg .emit (emitState (some symbol)) []
            remaining (symbol :: output))
          (some (Turing.haltList machine
            (remaining.reverse ++ symbol :: output)))
          firstStep (ih (emitState (some symbol)) (symbol :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- A canonical encoded word decodes in exactly `2n + 2` steps. -/
def decodeWord_evalsInTime (word : List Alphabet) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeAlphabetWord word))
      (some (Turing.haltList machine word))
      (2 * word.length + 2) := by
  have scan := scan_evalsInTime (emitState none) word [] []
  have emit := emit_evalsInTime (emitState none) word.reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (word.length + 1)
      (word.reverse.length + 1)
      (cfg .scan (emitState none)
        (encodeAlphabetWord word) [] [])
      (cfg .emit (emitState none) [] word.reverse [])
      (some (Turing.haltList machine
        (word.reverse.reverse ++ [])))
      (by simpa using scan) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg, List.length_reverse,
      List.reverse_reverse];
    omega

/-- The inverse word transcoder on canonical three-bit words. -/
noncomputable def decodeWordPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      encodeAlphabetWord
      (id : List Alphabet → List Alphabet)
      (id : List Alphabet → List Alphabet) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := Polynomial.C 2 + Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    have htime : 2 * word.length + 2 ≤
        (Polynomial.C 2 + Polynomial.X).eval
          (encodeAlphabetWord word).length := by
      simp [encodeAlphabetWord_length]
      omega
    simpa using
      (EvalsToInTime.mono
        (decodeWord_evalsInTime word) htime)

/-- The physical inverse word transcoder can be instantiated for any
public statement-word function. Injectivity is unnecessary because the
machine only changes alphabets; it does not decode semantic values. -/
noncomputable def unbitizeAnyWitness {α : Type}
    (encode : α → List Alphabet) :
    Turing.TM2ComputableInPolyTime
      (fun value => encodeAlphabetWord (encode value))
      encode (id : α → α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := decodeWordPolytimeWitness.time
  outputsFun value := by
    simpa [decodeWordPolytimeWitness] using
      decodeWordPolytimeWitness.outputsFun (encode value)

/-- Reuse the inverse machine to change the input alphabet of any type
with an injective statement-word encoding. -/
noncomputable def unbitizeInputWitness {α : Type}
    (encode : α → List Alphabet)
    (hinj : Function.Injective encode) :
    Turing.TM2ComputableInPolyTime
      (bitizedEncoding encode hinj).encode
      encode
      (id : α → α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := decodeWordPolytimeWitness.time
  outputsFun value := by
    simpa [bitizedEncoding_encode,
      decodeWordPolytimeWitness] using
      decodeWordPolytimeWitness.outputsFun (encode value)

end SymPlGH.Bridge.AlphabetDecodeMachine
