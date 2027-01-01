module

public import SymPlGH.Bridge.ChallengeListDeserializer.Definition

/-! Local transition equations for the framed-list deserializer. -/

@[expose] public section

namespace SymPlGH.Bridge.ListDeserializer

open SymPlGH.Statement
open Turing

/-- The deserializer starts in the initialisation phase with the word on the input stack. -/
theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .initialise reset word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The initialisation step pushes the opening bracket code and enters the scan phase. -/
theorem step_initialise (state : State)
    (input scratch output : List Bool) :
    machine.step (cfg .initialise state input scratch output) =
      some (cfg .scan state input
        ((encodeAlphabetSymbol .bra).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- On the first payload bit, the deserializer step writes that bit after a reversed comma code
    onto the scratch and enters the entry. -/
theorem step_payload_first (buffer : Option Bool)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan (buffer, true)
        (false :: bit :: remaining) scratch output) =
      some (cfg .scan inside remaining
        (bit :: (encodeAlphabetSymbol .comma).reverse ++ scratch)
        output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    inside, AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- On a later payload bit, the deserializer step writes that bit onto the scratch and remembers
    it. -/
theorem step_payload_rest (buffer : Option Bool)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan (buffer, false)
        (false :: bit :: remaining) scratch output) =
      some (cfg .scan (some bit, false) remaining
        (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- On a separator pair `true, false` the deserializer drops the pair, resets its state and keeps
    scanning, leaving scratch and output unchanged. -/
theorem step_separator (buffer : Option Bool)
    (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan (buffer, false)
        (true :: false :: remaining) scratch output) =
      some (cfg .scan reset remaining scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, reset]
  rfl

/-- An empty framed element still contributes its leading comma. -/
theorem step_separator_empty
    (remaining scratch output : List Bool) :
    machine.step
      (cfg .scan reset
        (true :: false :: remaining) scratch output) =
      some (cfg .scan reset remaining
        ((encodeAlphabetSymbol .comma).reverse ++ scratch)
        output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode, reset,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- On the final pair the deserializer writes the closing bracket code and enters the emit phase. -/
theorem step_finish (state : State)
    (scratch output : List Bool) :
    machine.step
      (cfg .scan state [true, true] scratch output) =
      some (cfg .emit (some true, state.2) []
        ((encodeAlphabetSymbol .ket).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- In the emit phase, the deserializer moves the top scratch bit to the output. -/
theorem step_emit_cons (state : State)
    (bit : Bool) (remaining output : List Bool) :
    machine.step (cfg .emit state [] (bit :: remaining) output) =
      some (cfg .emit (some bit, false) [] remaining
        (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the scratch stack is empty, the deserializer halts with its output. -/
theorem step_emit_nil (state : State)
    (output : List Bool) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg,
    wordStacks, reset]
  congr 2
  funext stack
  cases stack <;> rfl

end SymPlGH.Bridge.ListDeserializer
