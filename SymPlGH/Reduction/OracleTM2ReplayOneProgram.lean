module

public import SymPlGH.Reduction.OracleTM2OrdinaryTransitionProgram
public import SymPlGH.Reduction.OracleTM2AnswerInstallationProgram
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# One physical oracle-answer replay round

A bounded scan returns either the first pending query record or no query.
On a query, the supplied raw Boolean answer is installed on the designated
stack and execution resumes at the recorded continuation label.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- The exact encoded input for a scan followed by one raw answer. -/
noncomputable def replayOneInputEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding ((ℕ × m.Cfg) × List Bool) :=
  prodBitEncoding (scanInputBitEncoding m) bitstringEncoding

/-- One semantic replay round, failing when no request is exposed. -/
def replayOne (m : OracleTM2) (fuel : ℕ) (cfg : m.Cfg)
    (answer : List Bool) : Option m.Cfg :=
  (m.queryAtFuel fuel cfg).map
    (fun entry => m.answerCfg (fun _ => answer) entry.2.1 entry.2.2)

/-- A physical standard-TM2 program for one replay round. -/
noncomputable def replayOneProgram (m : OracleTM2) :
    Program ((ℕ × m.Cfg) × List Bool) (Option m.Cfg)
      (replayOneInputEncoding m)
      (optionBitEncoding (cfgBitEncoding m)) := by
  let C := cfgBitEncoding m
  let L := labelBitEncoding m
  let B := bitstringEncoding
  let Scan := scanInputBitEncoding m
  let I := replayOneInputEncoding m
  let Q := prodBitEncoding C L
  let Record := prodBitEncoding B Q
  let O := optionBitEncoding Record
  let scan : Program _ _ I Scan := projectFirst Scan B
  let answer : Program _ _ I B := projectSecond Scan B
  let found : Program _ _ I O := m.queryAtFuelProgram.comp scan
  let record : Program _ _ I Record :=
    (optionGetD Record ([], m.initial [], m.core.tm.main)).comp found
  let cfgAndNext : Program _ _ I Q :=
    (projectSecond B Q).comp record
  let before : Program _ _ I C :=
    (projectFirst C L).comp cfgAndNext
  let next : Program _ _ I L :=
    (projectSecond C L).comp cfgAndNext
  let installed : Program _ _ I C :=
    m.answerInstallationProgram.comp
      (before.fanout (next.fanout answer))
  let present : Program _ _ I boolBitEncoding :=
    (optionIsSome Record).comp found
  let success : Program _ _ I (optionBitEncoding C) :=
    (optionSome C).comp installed
  let failure : Program _ _ I (optionBitEncoding C) :=
    constant I (optionBitEncoding C) none
  exact (selectByBool (optionBitEncoding C)).comp
    (present.fanout (success.fanout failure))

/-- Running `m.replayOneProgram` on `((fuel, cfg), answer)` returns `m.replayOne fuel cfg answer`. -/
@[simp] theorem replayOneProgram_run (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) (answer : List Bool) :
    m.replayOneProgram.run ((fuel, cfg), answer) =
      m.replayOne fuel cfg answer := by
  rw [replayOneProgram]
  dsimp only [Program.comp, Program.fanout,
    Program.transport, Function.comp]
  simp only [projectFirst_run, projectSecond_run,
    queryAtFuelProgram_run, optionGetD_run,
    optionIsSome_run, answerInstallationProgram_run,
    optionSome_run, constant_run, selectByBool_run]
  cases h : m.queryAtFuel fuel cfg with
  | none =>
      simp [replayOne, h]
  | some entry =>
      simp [replayOne, h]

end PlanarHom.Complexity.OracleTM2
