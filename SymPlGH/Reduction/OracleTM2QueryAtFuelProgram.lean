module

public import SymPlGH.Reduction.OracleTM2BoundedScanStructured
public import SymPlGH.Reduction.OracleTM2ContinuationProgram
public import SymPlGH.Reduction.OracleTM2QueryInspectionProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical extraction of the first bounded oracle request

The bounded scanner supplies a configuration. A finite-control request
lookup selects the continuation, and the physical query-stack inspector
prints its raw Boolean word. This is conditional only on the supplied
single-transition standard-TM2 program.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- The exact structured encoding of an optional bounded query record. -/
noncomputable def boundedQueryBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      (Option (List Bool × m.Cfg × m.core.tm.Λ)) :=
  optionBitEncoding
    (prodBitEncoding
      bitstringEncoding
      (prodBitEncoding (cfgBitEncoding m) (labelBitEncoding m)))

/-- Inspect a configuration for an oracle request and package its query
word, retained configuration, and continuation label. -/
noncomputable def queryAtScannedCfgProgram (m : OracleTM2) :
    Program m.Cfg
      (Option (List Bool × m.Cfg × m.core.tm.Λ))
      (cfgBitEncoding m) (boundedQueryBitEncoding m) := by
  let C := cfgBitEncoding m
  let L := labelBitEncoding m
  let Q := prodBitEncoding C L
  let T := prodBitEncoding bitstringEncoding Q
  let O := optionBitEncoding T
  let next : Program _ _ C L :=
    (optionGetD L m.core.tm.main).comp m.continuationProgram
  let cfgAndNext : Program _ _ C Q :=
    (Program.identity C).fanout next
  let queryRecord : Program _ _ C T :=
    m.queryWordProgram.fanout cfgAndNext
  let present : Program _ _ C O :=
    (optionSome T).comp queryRecord
  let absent : Program _ _ C O :=
    constant C O none
  let guard : Program _ _ C boolBitEncoding :=
    (optionIsSome L).comp m.continuationProgram
  exact (selectByBool O).comp
    (guard.fanout (present.fanout absent))

/-- Running `m.queryAtScannedCfgProgram` on `cfg` returns `(m.continuation cfg).map (fun next =>
    (m.queryWord cfg, cfg, next))`. -/
@[simp] theorem queryAtScannedCfgProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    (m.queryAtScannedCfgProgram).run cfg =
      (m.continuation cfg).map
        (fun next => (m.queryWord cfg, cfg, next)) := by
  cases h : m.continuation cfg with
  | none =>
      simp [queryAtScannedCfgProgram, h]
  | some next =>
      simp [queryAtScannedCfgProgram, h]

/-- A standard-TM2 polynomial-time bounded-query extractor, given one
physical ordinary-transition machine. -/
noncomputable def queryAtFuelProgramOfTransition
    (m : OracleTM2)
    (body : Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition) :
    Program (ℕ × m.Cfg)
      (Option (List Bool × m.Cfg × m.core.tm.Λ))
      (scanInputBitEncoding m) (boundedQueryBitEncoding m) :=
  m.queryAtScannedCfgProgram.comp
    (m.ordinaryAdvanceProgramOfTransition body)

/-- The query program built from a transition program computes the query reached within the fuel. -/
@[simp] theorem queryAtFuelProgramOfTransition_run
    (m : OracleTM2)
    (body : Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition)
    (fuel : ℕ) (cfg : m.Cfg) :
    (m.queryAtFuelProgramOfTransition body).run (fuel, cfg) =
      m.queryAtFuel fuel cfg := by
  simp only [queryAtFuelProgramOfTransition, Program.comp_run,
    ordinaryAdvanceProgramOfTransition_run,
    queryAtScannedCfgProgram_run]
  dsimp only [queryAtFuel]
  cases m.continuation (m.ordinaryAdvance fuel cfg) <;>
    simp

end PlanarHom.Complexity.OracleTM2
