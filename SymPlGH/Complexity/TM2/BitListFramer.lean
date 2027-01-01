module

public import SymPlGH.Encoding.List
public import SymPlGH.Complexity.BitModel
public import SymPlGH.Complexity.SizeRelation
public import SymPlGH.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# Frame each bit of a Boolean word as a list entry

The raw word is copied backward to scratch. Reading scratch backward then
prepends one four-bit list-element frame to the output, after the final
two-bit list marker has been installed. This is a reusable linear-time
bridge from `bitstringEncoding` to `listBitEncoding boolBitEncoding`.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BitListFramer

open Turing
open SymPlGH.Complexity.TM2Run

/-- The stacks of the framer: input, scratch and output. -/
inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

/-- Every stack of the framer holds bits. -/
abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .scratch => Bool
  | .output => Bool

/-- The control labels of the framer. -/
inductive Label
  | initialise
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .scan, .emit}
  complete label := by cases label <;> simp

/-- The local state of the framer: an optional buffered bit. -/
abbrev State := Option Bool

/-- One finite program; four nested pushes construct each element frame. -/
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
        .push .output (fun _ => true)
          (.push .output (fun _ => true)
            (.goto fun _ => .scan))
    | .scan =>
        .pop .input (fun _ bit => bit)
          (.branch Option.isSome
            (.push .scratch (fun state => state.getD false)
              (.goto fun _ => .scan))
            (.goto fun _ => .emit))
    | .emit =>
        .pop .scratch (fun _ bit => bit)
          (.branch Option.isSome
            (.push .output (fun _ => false)
              (.push .output (fun _ => true)
                (.push .output (fun state => state.getD false)
                  (.push .output (fun _ => false)
                    (.goto fun _ => .emit)))))
            (.load (fun _ => none) .halt))

/-- The stack contents given by three bit words. -/
def wordStacks (input scratch output : List Bool) :
    ∀ stack : Stack, List (machine.Γ stack)
  | .input => input
  | .scratch => scratch
  | .output => output

/-- The configuration with a given label, state and stack contents. -/
def cfg (label : Label) (state : State)
    (input scratch output : List Bool) : machine.Cfg :=
  ⟨label, state, wordStacks input scratch output⟩

/-- Replacing the input stack of a framer configuration replaces the input argument. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Bool) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of a framer configuration replaces the scratch argument. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Bool) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of a framer configuration replaces the output argument. -/
@[simp] theorem wordStacks_update_output
    (input scratch output replacement : List Bool) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- The initial configuration on a word has that word on the input stack and empty scratch and
    output. -/
theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .initialise none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The initialisation step writes the list terminator to the output and starts scanning. -/
theorem step_initialise (state : State)
    (input scratch output : List Bool) :
    machine.step (cfg .initialise state input scratch output) =
      some (cfg .scan state input scratch
        (true :: true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- The scan moves one input bit to the scratch stack. -/
theorem step_scan_cons (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan state (bit :: remaining) scratch output) =
      some (cfg .scan (some bit)
        remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the input is exhausted, the scan ends and emission begins. -/
theorem step_scan_nil (state : State)
    (scratch output : List Bool) :
    machine.step (cfg .scan state [] scratch output) =
      some (cfg .emit none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- The machine writes one scratch bit to the output as a four-bit list-element frame. -/
theorem step_emit_cons (state : State)
    (bit : Bool) (remaining output : List Bool) :
    machine.step
      (cfg .emit state [] (bit :: remaining) output) =
      some (cfg .emit (some bit) [] remaining
        (false :: bit :: true :: false :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the scratch stack is empty, the machine halts with the output. -/
theorem step_emit_nil (state : State) (output : List Bool) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

/-- Scan all input bits onto scratch in reverse order. -/
def scan_evalsInTime (state : State)
    (input scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state input scratch output)
      (some (cfg .emit none []
        (input.reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_scan_nil state scratch output))
  | cons bit remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state (bit :: remaining) scratch output)
            (some (cfg .scan (some bit) remaining
              (bit :: scratch) output)) 1 :=
        evalsToInTimeOne machine.step
          (step_scan_cons state bit remaining scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .scan state (bit :: remaining) scratch output)
          (cfg .scan (some bit) remaining
            (bit :: scratch) output)
          (some (cfg .emit none []
            (remaining.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- The list-element frame of a Boolean `b` is `[false, b, true, false]`. -/
@[simp] theorem framedListElement_bool (bit : Bool) :
    framedListElement boolBitEncoding bit =
      [false, bit, true, false] := by
  simp [framedListElement, boolBitEncoding_encode,
    framedListPayload]

/-- Emit one four-bit frame per scratch bit, in original input order. -/
def emit_evalsInTime (state : State)
    (scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine
        (framedListBody boolBitEncoding scratch.reverse ++ output)))
      (scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa using
        (evalsToInTimeOne machine.step
          (step_emit_nil state output))
  | cons bit remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (bit :: remaining) output)
            (some (cfg .emit (some bit) [] remaining
              (false :: bit :: true :: false :: output))) 1 :=
        evalsToInTimeOne machine.step
          (step_emit_cons state bit remaining output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .emit state [] (bit :: remaining) output)
          (cfg .emit (some bit) [] remaining
            (false :: bit :: true :: false :: output))
          (some (Turing.haltList machine
            (framedListBody boolBitEncoding remaining.reverse ++
              (false :: bit :: true :: false :: output))))
          firstStep
          (ih (some bit) (false :: bit :: true :: false :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, framedListElement_bool,
          List.append_assoc]

/-- The complete machine frames a word in exactly `2n + 3` steps. -/
def frameWord_evalsInTime (word : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (Turing.haltList machine
        ((listBitEncoding boolBitEncoding).encode word)))
      (2 * word.length + 3) := by
  have initialise :
      StateTransition.EvalsToInTime machine.step
        (cfg .initialise none word [] [])
        (some (cfg .scan none word [] [true, true])) 1 :=
    evalsToInTimeOne machine.step
      (step_initialise none word [] [])
  have scan := scan_evalsInTime none word [] [true, true]
  have emit := emit_evalsInTime none word.reverse [true, true]
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 (word.length + 1)
      (cfg .initialise none word [] [])
      (cfg .scan none word [] [true, true])
      (some (cfg .emit none [] word.reverse [true, true]))
      initialise (by simpa using scan)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (word.length + 2)
      (word.reverse.length + 1)
      (cfg .initialise none word [] [])
      (cfg .emit none [] word.reverse [true, true])
      (some (Turing.haltList machine
        (framedListBody boolBitEncoding word.reverse.reverse ++
          [true, true])))
      (by simpa using firstTwo) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg, List.length_reverse,
      List.reverse_reverse, listBitEncoding_encode_eq_body];
    omega

/-- A uniform linear-time TM2 witness for framing raw Boolean words. -/
noncomputable def polytimeWitness :
    Turing.TM2ComputableInPolyTime
      bitstringEncoding.encode
      (listBitEncoding boolBitEncoding).encode
      (id : List Bool → List Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
  outputsFun word := by
    unfold Turing.TM2OutputsInTime
    convert frameWord_evalsInTime word using 1 <;>
      simp [bitstringEncoding_encode]; omega

/-- The framing map is polynomial-time computable between the two encodings. -/
theorem polytime :
    PolytimeComputable bitstringEncoding
      (listBitEncoding boolBitEncoding)
      (id : List Bool → List Bool) :=
  ⟨polytimeWitness⟩

/-- Every Boolean entry occupies exactly four bits, plus the final token. -/
@[simp] theorem framedBoolList_size (word : List Bool) :
    (listBitEncoding boolBitEncoding).size word =
      4 * word.length + 2 := by
  have count :
      listEncodingTokenCount boolBitEncoding word =
        2 * word.length + 1 := by
    induction word with
    | nil => rfl
    | cons bit word ih =>
        simp [listEncodingTokenCount,
          boolBitEncoding_size, ih]
        omega
  rw [listBitEncoding_size, count]
  omega

/-- The same physical machine frames the canonical bits of a natural. -/
noncomputable def natBitsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      (listBitEncoding boolBitEncoding).encode
      natBitEncoding.encode where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
  outputsFun value := by
    unfold Turing.TM2OutputsInTime
    convert frameWord_evalsInTime
      (natBitEncoding.encode value) using 1 <;>
      simp; omega

/-- Sending a natural number to its binary encoding, as a Boolean list, is polynomial-time
    computable. -/
theorem natBits_polytime :
    PolytimeComputable natBitEncoding
      (listBitEncoding boolBitEncoding)
      natBitEncoding.encode :=
  ⟨natBitsPolytimeWitness⟩

/-- Sending a natural number to its binary encoding, as a Boolean list, has polynomial output size. -/
theorem natBits_polynomialOutputSize :
    PolynomialOutputSize natBitEncoding
      (listBitEncoding boolBitEncoding)
      natBitEncoding.encode := by
  refine ⟨4, 1, ?_⟩
  intro value
  change
    (listBitEncoding boolBitEncoding).size
        (natBitEncoding.encode value) ≤
      4 * (natBitEncoding.size value + 1) ^ 1
  rw [framedBoolList_size]
  simp [BitEncoding.size]
  omega

end SymPlGH.Complexity.TM2BitListFramer
