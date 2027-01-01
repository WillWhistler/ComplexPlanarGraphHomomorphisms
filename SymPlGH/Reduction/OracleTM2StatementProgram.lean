module

public import SymPlGH.Reduction.OracleTM2StackUpdateProgram
public import SymPlGH.Reduction.OracleTM2ContinuationProgram
public import SymPlGH.Complexity.Structured.FiniteFunctionProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Physical compilation of a fixed TM2 instruction tree

Each source instruction has a fixed finite-control function and at most one
fixed-stack operation. The recursion follows the finite syntax tree of the
machine's statement; the encoded input stacks remain of arbitrary length.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Fixed finite encoding of the machine's internal state. -/
noncomputable def stateBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding m.core.tm.σ := by
  classical
  letI := m.core.tm.σFin
  exact finiteTypeBitEncoding m.core.tm.σ

/-- The statement interpreter's state-and-stack input encoding. -/
noncomputable def stmtInputBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      (m.core.tm.σ ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k))) :=
  prodBitEncoding (stateBitEncoding m) (stackBitEncoding m)

/-- Reinterpret the exact fields word as a complete configuration word. -/
noncomputable def fieldsToCfgProgram (m : OracleTM2) :
    Program
      ((Option m.core.tm.Λ × m.core.tm.σ) ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k)))
      m.Cfg
      (cfgFieldsBitEncoding m) (cfgBitEncoding m) := by
  let raw := Program.identity (cfgFieldsBitEncoding m)
  let buildCfg :
      ((Option m.core.tm.Λ × m.core.tm.σ) ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k))) → m.Cfg :=
    fun fields => ⟨fields.1.1, fields.1.2, fields.2⟩
  exact Program.ofPolytime
    (cfgFieldsBitEncoding m) (cfgBitEncoding m)
    buildCfg
    (PolytimeComputable.transport_encoding
      id buildCfg
      (by intro fields; rfl)
      (by intro fields; rfl)
      raw.polytime)

/-- The program assembles the configuration with the given label, state and stacks. -/
@[simp] theorem fieldsToCfgProgram_run (m : OracleTM2)
    (fields : (Option m.core.tm.Λ × m.core.tm.σ) ×
      ((k : m.core.tm.K) → List (m.core.tm.Γ k))) :
    (m.fieldsToCfgProgram).run fields =
      { l := fields.1.1, var := fields.1.2, stk := fields.2 } :=
  rfl

/-- Compile every fixed TM2 statement to an actual polynomial-time
standard-TM2 program over the encoded state and dependent stacks. -/
noncomputable def statementProgram (m : OracleTM2) :
    Turing.TM2.Stmt m.core.tm.Γ m.core.tm.Λ m.core.tm.σ →
    Program
      (m.core.tm.σ ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k)))
      m.Cfg
      (stmtInputBitEncoding m) (cfgBitEncoding m)
  | .push k function rest => by
      classical
      letI := m.core.tm.σFin
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let symbol : Program _ _ I (symbolBitEncoding m k) :=
        (finiteFunctionProgram V (symbolBitEncoding m k) function).comp state
      let updated : Program _ _ I S :=
        (m.stackPushProgram k).comp (stackValues.fanout symbol)
      exact (m.statementProgram rest).comp (state.fanout updated)
  | .peek k function rest => by
      classical
      letI := m.core.tm.σFin
      letI := m.finiteAlphabet k
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let A := symbolBitEncoding m k
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let head : Program _ _ I (optionBitEncoding A) :=
        (m.stackHeadProgram k).comp stackValues
      let newState : Program _ _ I V :=
        (finiteFunctionProgram
          (prodBitEncoding V (optionBitEncoding A)) V
          (fun pair => function pair.1 pair.2)).comp
            (state.fanout head)
      exact (m.statementProgram rest).comp
        (newState.fanout stackValues)
  | .pop k function rest => by
      classical
      letI := m.core.tm.σFin
      letI := m.finiteAlphabet k
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let A := symbolBitEncoding m k
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let head : Program _ _ I (optionBitEncoding A) :=
        (m.stackHeadProgram k).comp stackValues
      let newState : Program _ _ I V :=
        (finiteFunctionProgram
          (prodBitEncoding V (optionBitEncoding A)) V
          (fun pair => function pair.1 pair.2)).comp
            (state.fanout head)
      let updated : Program _ _ I S :=
        (m.stackPopProgram k).comp stackValues
      exact (m.statementProgram rest).comp
        (newState.fanout updated)
  | .load function rest => by
      classical
      letI := m.core.tm.σFin
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let newState : Program _ _ I V :=
        (finiteFunctionProgram V V function).comp state
      exact (m.statementProgram rest).comp
        (newState.fanout stackValues)
  | .branch function first second => by
      classical
      letI := m.core.tm.σFin
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let state : Program _ _ I V := projectFirst V S
      let guard : Program _ _ I boolBitEncoding :=
        (finiteFunctionProgram V boolBitEncoding function).comp state
      exact (selectByBool (cfgBitEncoding m)).comp
        (guard.fanout
          ((m.statementProgram first).fanout
            (m.statementProgram second)))
  | .goto function => by
      classical
      letI := m.core.tm.σFin
      letI : Inhabited m.core.tm.σ := ⟨m.core.tm.initialState⟩
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let L := labelBitEncoding m
      let C := prodBitEncoding (optionBitEncoding L) V
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let next : Program _ _ I L :=
        (finiteFunctionProgram V L function).comp state
      let control : Program _ _ I C :=
        ((optionSome L).comp next).fanout state
      exact m.fieldsToCfgProgram.comp
        (control.fanout stackValues)
  | .halt => by
      let V := stateBitEncoding m
      let S := stackBitEncoding m
      let I := stmtInputBitEncoding m
      let L := labelBitEncoding m
      let O := optionBitEncoding L
      let C := prodBitEncoding O V
      let state : Program _ _ I V := projectFirst V S
      let stackValues : Program _ _ I S := projectSecond V S
      let control : Program _ _ I C :=
        (constant I O none).fanout state
      exact m.fieldsToCfgProgram.comp
        (control.fanout stackValues)

/-- The compiled physical program has exactly mathlib's `stepAux`
semantics for every fixed TM2 statement. -/
theorem statementProgram_run (m : OracleTM2)
    (statement : Turing.TM2.Stmt
      m.core.tm.Γ m.core.tm.Λ m.core.tm.σ)
    (state : m.core.tm.σ)
    (stackValues : (k : m.core.tm.K) → List (m.core.tm.Γ k)) :
    (m.statementProgram statement).run (state, stackValues) =
      Turing.TM2.stepAux statement state stackValues := by
  classical
  induction statement generalizing state stackValues with
  | push k function rest ih =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [projectFirst_run, projectSecond_run,
        finiteFunctionProgram_run, stackPushProgram_run,
        Turing.TM2.stepAux]
      exact ih _ _
  | peek k function rest ih =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [projectFirst_run, projectSecond_run,
        finiteFunctionProgram_run, stackHeadProgram_run,
        Turing.TM2.stepAux]
      exact ih _ _
  | pop k function rest ih =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [projectFirst_run, projectSecond_run,
        finiteFunctionProgram_run, stackHeadProgram_run,
        stackPopProgram_run, Turing.TM2.stepAux]
      exact ih _ _
  | load function rest ih =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [projectFirst_run, projectSecond_run,
        finiteFunctionProgram_run, Turing.TM2.stepAux]
      exact ih _ _
  | branch function first second ihFirst ihSecond =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [projectFirst_run, finiteFunctionProgram_run,
        selectByBool_run, Turing.TM2.stepAux]
      cases function state <;>
        simp [ihFirst, ihSecond] <;> rfl
  | goto function =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp [projectFirst_run, projectSecond_run,
        finiteFunctionProgram_run, fieldsToCfgProgram_run,
        optionSome_run, Turing.TM2.stepAux]
      rfl
  | halt =>
      rw [statementProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp [projectFirst_run, projectSecond_run,
        fieldsToCfgProgram_run, constant_run,
        Turing.TM2.stepAux]
      rfl

end PlanarHom.Complexity.OracleTM2
