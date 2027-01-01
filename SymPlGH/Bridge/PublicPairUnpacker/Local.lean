module

public import SymPlGH.Bridge.PublicPairUnpacker.Definition

/-!
# Local transitions of the public pair unpacker
-/

@[expose] public section

namespace SymPlGH.Bridge.PublicPairUnpacker

open SymPlGH.Statement
open Turing

/-- On the opening bracket, the unpacker leaves the start phase. -/
theorem step_start (state : State)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .start state (.bra :: remaining) first second output) =
    some (cfg .first (some .bra)
      remaining first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- While reading the first component, the pair unpacker copies each symbol other than a comma onto
    the first component. -/
theorem step_first_cons (state : State)
    (symbol : Alphabet) (hcomma : symbol ≠ .comma)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .first state (symbol :: remaining) first second output) =
    some (cfg .first (some symbol)
      remaining (symbol :: first) second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, hcomma]
  rfl

/-- While reading the first component, on a comma the pair unpacker moves to reading the second
    component. -/
theorem step_first_comma (state : State)
    (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .first state (.comma :: remaining) first second output) =
    some (cfg .second (some .comma)
      remaining first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- While reading the second component, the unpacker copies each symbol onto the second component. -/
theorem step_second_cons (state : State)
    (symbol : Alphabet) (remaining first second : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .second state (symbol :: remaining) first second output) =
    some (cfg .second (some symbol)
      remaining first (symbol :: second) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- When the input is exhausted, the unpacker moves to the phase that skips the outer closing
    bracket. -/
theorem step_second_nil (state : State)
    (first second : List Alphabet) (output : List Bool) :
    machine.step (cfg .second state [] first second output) =
    some (cfg .skipOuterKet none [] first second output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- On the outer closing bracket, the pair unpacker moves to emitting the second component. -/
theorem step_skip_outerKet (state : State)
    (remaining first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .skipOuterKet state [] first (.ket :: remaining) output) =
    some (cfg .emitSecond (some .ket)
      [] first remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- In the second emit phase, the unpacker writes the top symbol of the second component. -/
theorem step_emitSecond_cons (state : State)
    (symbol : Alphabet) (remaining first : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .emitSecond state [] first (symbol :: remaining) output) =
    some (cfg .emitSecond (some symbol)
      [] first remaining
      (encodeAlphabetSymbol symbol ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, pushCode,
    AlphabetMachine.symbolCode_eq_bits]
  rfl

/-- When the second component is used up, the unpacker moves to the delimiter phase. -/
theorem step_emitSecond_nil (state : State)
    (first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .emitSecond state [] first [] output) =
    some (cfg .delimiter none [] first [] output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- After the delimiter, the unpacker emits the first component. -/
theorem step_delimiter (state : State)
    (first : List Alphabet) (output : List Bool) :
    machine.step
      (cfg .delimiter state [] first [] output) =
    some (cfg .emitFirst state [] first [] (true :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks]
  rfl

/-- In the first emit phase, the unpacker writes the top symbol of the first component. -/
theorem step_emitFirst_cons (state : State)
    (symbol : Alphabet) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
      (cfg .emitFirst state [] (symbol :: remaining) [] output) =
    some (cfg .emitFirst (some symbol)
      [] remaining []
      (productFirstPayload (encodeAlphabetSymbol symbol) ++
        output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, wordStacks, pushFramedCode,
    AlphabetMachine.symbolCode_eq_bits,
    productFirstPayload]
  rfl

/-- When the first component is emitted, the unpacker halts with its output. -/
theorem step_emitFirst_nil (state : State)
    (output : List Bool) :
    machine.step
      (cfg .emitFirst state [] [] [] output) =
    some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg, wordStacks]
  congr 2
  funext stack
  cases stack <;> rfl

end SymPlGH.Bridge.PublicPairUnpacker
