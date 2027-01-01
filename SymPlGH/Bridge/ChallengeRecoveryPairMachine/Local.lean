module

public import SymPlGH.Bridge.ChallengeRecoveryPairMachine.Definition

/-! Local transition equations for the recovery-pair bitizer. -/

@[expose] public section

namespace SymPlGH.Bridge.RecoveryPairMachine

open SymPlGH.Statement
open Turing

/-- The bitizer starts in the initialisation phase with the word on the input stack. -/
theorem initList_eq_cfg (word : List Bool) :
    Turing.initList machine word =
      cfg .initialise none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- The initialisation step writes the opening code and enters the first field. -/
theorem step_initialise (state : State)
    (input scratch output : List Bool) :
    machine.step (cfg .initialise state input scratch output) =
      some (cfg .first state input
        ((encodeAlphabetSymbol .bra).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- In the first field, a payload pair copies its bit. -/
theorem step_first_payload (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .first state (false :: bit :: remaining) scratch output) =
      some (cfg .first (some bit) remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- In the first field, a delimiter moves to the second field. -/
theorem step_first_delimiter (state : State)
    (remaining scratch output : List Bool) :
    machine.step
      (cfg .first state (true :: remaining) scratch output) =
      some (cfg .second (some true) remaining
        ((encodeAlphabetSymbol .comma).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- In the second field, each bit is copied. -/
theorem step_second_cons (state : State)
    (bit : Bool) (remaining scratch output : List Bool) :
    machine.step
      (cfg .second state (bit :: remaining) scratch output) =
      some (cfg .second (some bit) remaining (bit :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the second field is exhausted, the bitizer writes the closing code and enters the emit
    phase. -/
theorem step_second_nil (state : State)
    (scratch output : List Bool) :
    machine.step (cfg .second state [] scratch output) =
      some (cfg .emit none []
        ((encodeAlphabetSymbol .ket).reverse ++ scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- In the emit phase, the bitizer moves the top scratch bit to the output. -/
theorem step_emit_cons (state : State)
    (bit : Bool) (remaining output : List Bool) :
    machine.step (cfg .emit state [] (bit :: remaining) output) =
      some (cfg .emit (some bit) [] remaining (bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

/-- When the scratch stack is empty, the bitizer halts with its output. -/
theorem step_emit_nil (state : State)
    (output : List Bool) :
    machine.step (cfg .emit state [] [] output) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList,
    cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end SymPlGH.Bridge.RecoveryPairMachine
