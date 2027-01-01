module

public import SymPlGH.Reduction.OracleTM2StatementProgram
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Physical projections from a complete TM2 configuration

The configuration encoding is a product of finite control and dependent
stacks. These programs expose its optional label and its state/stack payload
without decoding arbitrary stack contents.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Read the optional finite-control label from a complete configuration. -/
noncomputable def currentLabelProgram (m : OracleTM2) :
    Program m.Cfg (Option m.core.tm.Λ)
      (cfgBitEncoding m)
      (optionBitEncoding (labelBitEncoding m)) := by
  let O := optionBitEncoding (labelBitEncoding m)
  let V := stateBitEncoding m
  let C := prodBitEncoding O V
  let S := stackBitEncoding m
  let raw : Program _ _ (prodBitEncoding C S) O :=
    (projectFirst O V).comp (projectFirst C S)
  exact Program.ofPolytime
    (cfgBitEncoding m) O (fun cfg : m.Cfg => cfg.l)
    (PolytimeComputable.transport_encoding
      (fun cfg : m.Cfg => ((cfg.l, cfg.var), cfg.stk))
      (fun cfg : m.Cfg => cfg.l)
      (by intro cfg; rfl)
      (by intro cfg; rfl)
      raw.polytime)

/-- The program reads the label of a configuration. -/
@[simp] theorem currentLabelProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    (m.currentLabelProgram).run cfg = cfg.l :=
  rfl

/-- Read the state and all stacks as the statement interpreter's physical
input word. -/
noncomputable def statementPayloadProgram (m : OracleTM2) :
    Program m.Cfg
      (m.core.tm.σ ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k)))
      (cfgBitEncoding m) (stmtInputBitEncoding m) := by
  let O := optionBitEncoding (labelBitEncoding m)
  let V := stateBitEncoding m
  let C := prodBitEncoding O V
  let S := stackBitEncoding m
  let F := prodBitEncoding C S
  let control : Program _ _ F C := projectFirst C S
  let state : Program _ _ F V :=
    (projectSecond O V).comp control
  let stackValues : Program _ _ F S := projectSecond C S
  let raw : Program _ _ F (stmtInputBitEncoding m) :=
    state.fanout stackValues
  exact Program.ofPolytime
    (cfgBitEncoding m) (stmtInputBitEncoding m)
    (fun cfg : m.Cfg => (cfg.var, cfg.stk))
    (PolytimeComputable.transport_encoding
      (fun cfg : m.Cfg => ((cfg.l, cfg.var), cfg.stk))
      (fun cfg : m.Cfg => (cfg.var, cfg.stk))
      (by intro cfg; rfl)
      (by intro cfg; rfl)
      raw.polytime)

/-- The program reads the state and stacks of a configuration. -/
@[simp] theorem statementPayloadProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    (m.statementPayloadProgram).run cfg = (cfg.var, cfg.stk) :=
  rfl

end PlanarHom.Complexity.OracleTM2
