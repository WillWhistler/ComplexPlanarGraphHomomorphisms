module

public import SymPlGH.Reduction.OracleTM2StepInputProgram
public import SymPlGH.Complexity.Structured.FiniteFunctionProgram
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Physical dispatch over the finite TM2 label set

The machine statement at each label is fixed program data. A finite list
of labels selects the matching compiled statement from the current optional
label; an absent or unmatched label leaves the configuration unchanged.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- A physical dispatcher for a fixed list of finite-control labels. -/
noncomputable def finiteDispatchProgram (m : OracleTM2) :
    List m.core.tm.Λ →
      Program m.Cfg m.Cfg (cfgBitEncoding m) (cfgBitEncoding m)
  | [] => Program.identity (cfgBitEncoding m)
  | label :: rest => by
      classical
      letI := m.core.tm.ΛFin
      let C := cfgBitEncoding m
      let O := optionBitEncoding (labelBitEncoding m)
      let guard : Program _ _ C boolBitEncoding :=
        (finiteFunctionProgram O boolBitEncoding
          (fun current => decide (current = some label))).comp
            m.currentLabelProgram
      let selected : Program _ _ C C :=
        (m.statementProgram (m.core.tm.m label)).comp
          m.statementPayloadProgram
      exact (selectByBool C).comp
        (guard.fanout
          (selected.fanout (m.finiteDispatchProgram rest)))

/-- A halted configuration is unchanged by every finite dispatch list. -/
theorem finiteDispatchProgram_none (m : OracleTM2)
    (labels : List m.core.tm.Λ) (cfg : m.Cfg)
    (hlabel : cfg.l = none) :
    (m.finiteDispatchProgram labels).run cfg = cfg := by
  induction labels with
  | nil => rfl
  | cons label rest ih =>
      rw [finiteDispatchProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [currentLabelProgram_run, finiteFunctionProgram_run,
        statementPayloadProgram_run, statementProgram_run,
        hlabel]
      exact ih

/-- A listed label executes exactly its fixed mathlib TM2 statement. -/
theorem finiteDispatchProgram_some (m : OracleTM2)
    (labels : List m.core.tm.Λ) (cfg : m.Cfg)
    (label : m.core.tm.Λ)
    (hlabel : cfg.l = some label)
    (hmem : label ∈ labels) :
    (m.finiteDispatchProgram labels).run cfg =
      Turing.TM2.stepAux (m.core.tm.m label) cfg.var cfg.stk := by
  induction labels with
  | nil => cases hmem
  | cons first rest ih =>
      rw [finiteDispatchProgram]
      dsimp only [Program.comp, Program.fanout,
        Program.transport, Function.comp]
      simp only [currentLabelProgram_run, finiteFunctionProgram_run,
        statementPayloadProgram_run, statementProgram_run,
        hlabel]
      by_cases heq : label = first
      · subst first
        simp
        rfl
      · have hskip : (some label : Option m.core.tm.Λ) ≠ some first := by
          simpa using heq
        have htail : label ∈ rest :=
          (List.mem_cons.mp hmem).resolve_left heq
        simp only [hskip, decide_false]
        exact ih htail

end PlanarHom.Complexity.OracleTM2
