module

public import SymPlGH.Reduction.OracleTM2FiniteDispatchProgram
public import SymPlGH.Reduction.OracleTM2BoundedScanStructured
public import SymPlGH.Reduction.OracleTM2QueryAtFuelProgram
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Physical ordinary transition for a fixed oracle TM2 machine

The finite machine table is compiled by dispatch over its labels. A pending
oracle request holds the configuration fixed. This supplies the physical
one-transition program required by bounded scanning.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Dispatch over every label of the fixed TM2 machine. -/
noncomputable def finiteMachineStepProgram (m : OracleTM2) :
    Program m.Cfg m.Cfg (cfgBitEncoding m) (cfgBitEncoding m) := by
  classical
  letI := m.core.tm.ΛFin
  exact m.finiteDispatchProgram Finset.univ.toList

/-- The totalized mathlib TM2 step is computed by finite dispatch. -/
theorem finiteMachineStepProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    m.finiteMachineStepProgram.run cfg =
      (m.core.tm.step cfg).getD cfg := by
  classical
  letI := m.core.tm.ΛFin
  cases hlabel : cfg.l with
  | none =>
      have hstep : m.core.tm.step cfg = none := by
        cases cfg with
        | mk current state stackValues =>
            cases current <;> (simp_all [Turing.TM2.step]; try rfl)
      rw [finiteMachineStepProgram]
      rw [m.finiteDispatchProgram_none _ cfg hlabel, hstep]
      rfl
  | some label =>
      have hstep : m.core.tm.step cfg =
          some (Turing.TM2.stepAux (m.core.tm.m label)
            cfg.var cfg.stk) := by
        cases cfg with
        | mk current state stackValues =>
            cases current <;> (simp_all [Turing.TM2.step]; try rfl)
      rw [finiteMachineStepProgram]
      rw [m.finiteDispatchProgram_some _ cfg label hlabel
        (Finset.mem_toList.mpr (Finset.mem_univ label)), hstep]
      rfl

/-- One physical ordinary step, holding a pending query fixed. -/
noncomputable def ordinaryTransitionProgram (m : OracleTM2) :
    Program m.Cfg m.Cfg (cfgBitEncoding m) (cfgBitEncoding m) := by
  let C := cfgBitEncoding m
  let L := labelBitEncoding m
  let guard : Program _ _ C boolBitEncoding :=
    (optionIsSome L).comp m.continuationProgram
  exact (selectByBool C).comp
    (guard.fanout
      ((Program.identity C).fanout m.finiteMachineStepProgram))

/-- Running `m.ordinaryTransitionProgram` on `cfg` returns `m.ordinaryTransition cfg`. -/
@[simp] theorem ordinaryTransitionProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    m.ordinaryTransitionProgram.run cfg =
      m.ordinaryTransition cfg := by
  simp only [ordinaryTransitionProgram, Program.comp_run,
    Program.fanout_run, optionIsSome_run, continuationProgram_run,
    Program.identity_run, finiteMachineStepProgram_run,
    selectByBool_run]
  cases h : m.continuation cfg <;>
    simp [ordinaryTransition, h]

/-- A standard TM2 polynomial-time implementation of one ordinary
transition on the exact complete-configuration encoding. -/
noncomputable def ordinaryTransitionTM2 (m : OracleTM2) :
    Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition := by
  have hfun : m.ordinaryTransitionProgram.run =
      m.ordinaryTransition :=
    funext m.ordinaryTransitionProgram_run
  have hp := m.ordinaryTransitionProgram.polytime
  rw [hfun] at hp
  exact Classical.choice hp

/-- Physical bounded scanning with no transition-machine premise. -/
noncomputable def ordinaryAdvanceProgram (m : OracleTM2) :
    Program (ℕ × m.Cfg) m.Cfg
      (scanInputBitEncoding m) (cfgBitEncoding m) :=
  m.ordinaryAdvanceProgramOfTransition m.ordinaryTransitionTM2

/-- Running `m.ordinaryAdvanceProgram` on `(fuel, cfg)` returns `m.ordinaryAdvance fuel cfg`. -/
@[simp] theorem ordinaryAdvanceProgram_run (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) :
    m.ordinaryAdvanceProgram.run (fuel, cfg) =
      m.ordinaryAdvance fuel cfg :=
  m.ordinaryAdvanceProgramOfTransition_run _ fuel cfg

/-- Physical extraction of the first query reached by a bounded scan. -/
noncomputable def queryAtFuelProgram (m : OracleTM2) :
    Program (ℕ × m.Cfg)
      (Option (List Bool × m.Cfg × m.core.tm.Λ))
      (scanInputBitEncoding m) (boundedQueryBitEncoding m) :=
  m.queryAtFuelProgramOfTransition m.ordinaryTransitionTM2

/-- The program computes the query reached within the fuel. -/
@[simp] theorem queryAtFuelProgram_run (m : OracleTM2)
    (fuel : ℕ) (cfg : m.Cfg) :
    m.queryAtFuelProgram.run (fuel, cfg) =
      m.queryAtFuel fuel cfg :=
  m.queryAtFuelProgramOfTransition_run _ fuel cfg

end PlanarHom.Complexity.OracleTM2
