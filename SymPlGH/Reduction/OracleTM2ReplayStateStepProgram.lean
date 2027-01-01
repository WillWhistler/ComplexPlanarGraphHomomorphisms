module

public import SymPlGH.Reduction.OracleTM2ReplayOneProgram
public import SymPlGH.Complexity.Structured.PlanarHomProduct
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant

/-!
# Physical replay state for repeated oracle answers

The state carries the same unary scan fuel and either a live complete
configuration or failure. A failed scan remains failed on later answers.
The complete state is represented with the bounded scanner's exact codec.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- The exact unary-fuel codec used by PlanarHom's bounded scanner. -/
def scanFuelBitEncoding : SymPlGH.BitEncoding ℕ :=
  PlanarHom.Complexity.BitEncoding.unaryNat.toFinEncoding

/-- Failed replay states use an option tag around the complete scan word. -/
noncomputable def replayStateBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding (Option (ℕ × m.Cfg)) :=
  optionBitEncoding (scanInputBitEncoding m)

/-- A physical answer step consumes a state and a raw Boolean answer. -/
noncomputable def replayStateStepInputEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      (Option (ℕ × m.Cfg) × List Bool) :=
  prodBitEncoding (replayStateBitEncoding m) bitstringEncoding

/-- Semantic replay state transition, retaining the scan fuel. -/
def replayStateStep (m : OracleTM2)
    (state : Option (ℕ × m.Cfg))
    (answer : List Bool) : Option (ℕ × m.Cfg) :=
  state.bind (fun pair =>
    (m.replayOne pair.1 pair.2 answer).map
      (fun cfg => (pair.1, cfg)))

/-- One exact standard-TM2 replay state transition. -/
noncomputable def replayStateStepProgram (m : OracleTM2) :
    Program (Option (ℕ × m.Cfg) × List Bool)
      (Option (ℕ × m.Cfg))
      (replayStateStepInputEncoding m)
      (replayStateBitEncoding m) := by
  let C := cfgBitEncoding m
  let Scan := scanInputBitEncoding m
  let State := replayStateBitEncoding m
  let B := bitstringEncoding
  let I := replayStateStepInputEncoding m
  let old : Program _ _ I State := projectFirst State B
  let answer : Program _ _ I B := projectSecond State B
  let source : Program _ _ I Scan :=
    (optionGetD Scan (0, m.initial [])).comp old
  let one : Program _ _ I (optionBitEncoding C) :=
    m.replayOneProgram.comp (source.fanout answer)
  let found : Program _ _ I boolBitEncoding :=
    (optionIsSome C).comp one
  let nextCfg : Program _ _ I C :=
    (optionGetD C (m.initial [])).comp one
  let fuel : Program _ _ I scanFuelBitEncoding :=
    (planarHomProjectFirst scanFuelBitEncoding C).comp source
  let nextScan : Program _ _ I Scan :=
    planarHomFanout fuel nextCfg
  let success : Program _ _ I State :=
    (optionSome Scan).comp nextScan
  let failure : Program _ _ I State :=
    constant I State none
  let updated : Program _ _ I State :=
    (selectByBool State).comp
      (found.fanout (success.fanout failure))
  let live : Program _ _ I boolBitEncoding :=
    (optionIsSome Scan).comp old
  exact (selectByBool State).comp
    (live.fanout (updated.fanout failure))

/-- The program computes one replay state step. -/
@[simp] theorem replayStateStepProgram_run (m : OracleTM2)
    (state : Option (ℕ × m.Cfg))
    (answer : List Bool) :
    m.replayStateStepProgram.run (state, answer) =
      m.replayStateStep state answer := by
  rw [replayStateStepProgram]
  dsimp only [Program.comp, Program.fanout,
    Program.transport, Function.comp]
  simp only [projectFirst_run, projectSecond_run,
    optionGetD_run, optionIsSome_run,
    planarHomFanout_run, optionSome_run,
    constant_run, selectByBool_run]
  cases state with
  | none =>
      simp [replayStateStep]
  | some pair =>
      rcases pair with ⟨fuel, cfg⟩
      cases h : m.replayOne fuel cfg answer with
      | none =>
          simp [replayStateStep, h]
      | some next =>
          simp [replayStateStep, h]

end PlanarHom.Complexity.OracleTM2
