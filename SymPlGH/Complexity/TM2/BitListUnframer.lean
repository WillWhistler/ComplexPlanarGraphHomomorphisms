module

public import SymPlGH.Complexity.TM2.BitListFramer

/-!
# Unframe a canonical Boolean list to its raw bit word

The machine reads one four-bit Boolean element frame per transition,
then reverses the captured bits onto the output stack. The final two-bit
list marker is consumed before output. Its run takes two steps per list
element, plus two final steps.
-/

@[expose] public section

namespace SymPlGH.Complexity.TM2BitListUnframer

open Turing
open SymPlGH.Complexity.TM2Run

/-- The stacks of the unframer: input, scratch and output. -/
inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

/-- Every stack of the unframer holds bits. -/
abbrev stackAlphabet : Stack → Type
  | .input => Bool
  | .scratch => Bool
  | .output => Bool

/-- The control labels of the unframer. -/
inductive Label
  | scan
  | emit
  deriving DecidableEq

instance : Fintype Label where
  elems := {.scan, .emit}
  complete label := by cases label <;> simp

/-- The local state of the unframer: an optional buffered bit. -/
abbrev State := Option Bool

/-- One fixed finite TM2. It need only agree with the specification on
canonical framed-list words. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Λ := Label
  main := .scan
  σ := State
  initialState := none
  m
    | .scan =>
        .pop .input (fun _ first => first)
          (.branch (fun state => state.getD true)
            (.pop .input (fun _ _ => none)
              (.goto fun _ => .emit))
            (.pop .input (fun _ bit => bit)
              (.pop .input (fun state _ => state)
                (.pop .input (fun state _ => state)
                  (.push .scratch (fun state => state.getD false)
                    (.goto fun _ => .scan))))))
    | .emit =>
        .pop .scratch (fun _ bit => bit)
          (.branch Option.isSome
            (.push .output (fun state => state.getD false)
              (.goto fun _ => .emit))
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

/-- Replacing the input stack of an unframer configuration replaces the input argument. -/
@[simp] theorem wordStacks_update_input
    (input replacement scratch output : List Bool) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the scratch stack of an unframer configuration replaces the scratch argument. -/
@[simp] theorem wordStacks_update_scratch
    (input scratch replacement output : List Bool) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

/-- Replacing the output stack of an unframer configuration replaces the output argument. -/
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
      cfg .scan none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The scan reads one four-bit element frame and moves its bit to the scratch stack. -/
theorem step_scan_cons (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan state
        (framedListElement boolBitEncoding bit ++ remaining)
        scratch output) =
      some (cfg .scan (some bit)
        remaining (bit :: scratch) output) := by
  simp [SymPlGH.Complexity.TM2BitListFramer.framedListElement_bool,
    Turing.FinTM2.step, Turing.TM2.step, Turing.TM2.stepAux, cfg]
  rfl

/-- The list terminator ends the scan and starts emission. -/
theorem step_scan_finish (state : State)
    (scratch output : List Bool) :
    machine.step (cfg .scan state [true, true] scratch output) =
      some (cfg .emit none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- The machine moves one scratch bit to the output. -/
theorem step_emit_cons (state : State)
    (bit : Bool) (remaining output : List Bool) :
    machine.step (cfg .emit state [] (bit :: remaining) output) =
      some (cfg .emit (some bit) [] remaining
        (bit :: output)) := by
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

/-- The timed run of the machine through its `scan` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def scan_evalsInTime (state : State)
    (bits scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state
        ((listBitEncoding boolBitEncoding).encode bits)
        scratch output)
      (some (cfg .emit none []
        (bits.reverse ++ scratch) output))
      (bits.length + 1) := by
  induction bits generalizing state scratch with
  | nil =>
      simpa [listBitEncoding_encode_eq_body] using
        (evalsToInTimeOne machine.step
          (step_scan_finish state scratch output))
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan state
              ((listBitEncoding boolBitEncoding).encode
                (bit :: bits)) scratch output)
            (some (cfg .scan (some bit)
              ((listBitEncoding boolBitEncoding).encode bits)
              (bit :: scratch) output)) 1 := by
        simpa only [listBitEncoding_encode_cons] using
          evalsToInTimeOne machine.step
            (step_scan_cons state bit
              ((listBitEncoding boolBitEncoding).encode bits)
              scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (bits.length + 1)
          (cfg .scan state
            ((listBitEncoding boolBitEncoding).encode
              (bit :: bits)) scratch output)
          (cfg .scan (some bit)
            ((listBitEncoding boolBitEncoding).encode bits)
            (bit :: scratch) output)
          (some (cfg .emit none []
            (bits.reverse ++ bit :: scratch) output))
          firstStep (ih (some bit) (bit :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- The timed run of the machine through its `emit` phase from the given configuration: the
    configuration it reaches and a bound on the number of steps. -/
def emit_evalsInTime (state : State)
    (scratch output : List Bool) :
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
  | cons bit scratch ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (bit :: scratch) output)
            (some (cfg .emit (some bit) [] scratch
              (bit :: output))) 1 :=
        evalsToInTimeOne machine.step
          (step_emit_cons state bit scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (scratch.length + 1)
          (cfg .emit state [] (bit :: scratch) output)
          (cfg .emit (some bit) [] scratch (bit :: output))
          (some (Turing.haltList machine
            (scratch.reverse ++ bit :: output)))
          firstStep (ih (some bit) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- The complete unframer takes exactly two transitions per Boolean
list entry plus two terminal transitions. -/
def unframeWord_evalsInTime (bits : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        ((listBitEncoding boolBitEncoding).encode bits))
      (some (Turing.haltList machine bits))
      (2 * bits.length + 2) := by
  have scan := scan_evalsInTime none bits [] []
  have emit := emit_evalsInTime none bits.reverse []
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (bits.length + 1) (bits.reverse.length + 1)
      (cfg .scan none
        ((listBitEncoding boolBitEncoding).encode bits) [] [])
      (cfg .emit none [] bits.reverse [])
      (some (Turing.haltList machine
        (bits.reverse.reverse ++ [])))
      (by simpa using scan) emit
  convert complete using 1 <;>
    simp [initList_eq_cfg]; omega

/-- Genuine polynomial-time TM2 witness from the canonical framed
Boolean-list code to the raw bit word. -/
noncomputable def polytimeWitness :
    Turing.TM2ComputableInPolyTime
      (listBitEncoding boolBitEncoding).encode
      bitstringEncoding.encode
      (id : List Bool → List Bool) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.X
  outputsFun bits := by
    have hsize :
        ((listBitEncoding boolBitEncoding).encode bits).length =
          4 * bits.length + 2 := by
      simpa only [BitEncoding.size] using
        SymPlGH.Complexity.TM2BitListFramer.framedBoolList_size bits
    unfold Turing.TM2OutputsInTime
    have run := EvalsToInTime.mono
      (unframeWord_evalsInTime bits)
      (secondBound :=
        (Polynomial.C 2 + Polynomial.X).eval
          ((listBitEncoding boolBitEncoding).encode bits).length)
      (by simp [hsize, Polynomial.eval_add, Polynomial.eval_X]; omega)
    convert run using 1 <;> simp [bitstringEncoding_encode]

end SymPlGH.Complexity.TM2BitListUnframer
