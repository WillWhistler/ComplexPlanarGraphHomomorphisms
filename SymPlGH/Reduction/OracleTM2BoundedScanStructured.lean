module

public import SymPlGH.Reduction.OracleTM2BoundedScanProgram
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Structured bounded scanning of an oracle machine

The bounded-iteration compiler uses its own unary-fuel/product
codeword. This module exposes precisely that word as a local bit encoding
and registers the actual compiled TM2 as a structured program.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The exact binary input representation used by the bounded-iteration
machine: PlanarHom's unary fuel followed by its framed configuration. -/
noncomputable def scanInputBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding (ℕ × m.Cfg) :=
  ((PlanarHom.Complexity.BitEncoding.unaryNat).prod
    m.compilerCfgCode).toFinEncoding

/-- A supplied physical one-step implementation gives a structured
polynomial-time bounded scanner over the exact compiler input code. -/
noncomputable def ordinaryAdvanceProgramOfTransition
    (m : OracleTM2)
    (body : Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition) :
    Program (ℕ × m.Cfg) m.Cfg
      (scanInputBitEncoding m) (cfgBitEncoding m) :=
  Program.ofPolytime
    (scanInputBitEncoding m) (cfgBitEncoding m)
    (fun input => m.ordinaryAdvance input.1 input.2)
    ⟨m.ordinaryAdvancePolytimeOfTransition body⟩

/-- The advance program built from a transition program computes the ordinary advance. -/
@[simp] theorem ordinaryAdvanceProgramOfTransition_run
    (m : OracleTM2)
    (body : Turing.TM2ComputableInPolyTime
      m.compilerCfgCode.toFinEncoding.encode
      m.compilerCfgCode.toFinEncoding.encode
      m.ordinaryTransition)
    (fuel : ℕ) (cfg : m.Cfg) :
    (m.ordinaryAdvanceProgramOfTransition body).run (fuel, cfg) =
      m.ordinaryAdvance fuel cfg :=
  rfl

end PlanarHom.Complexity.OracleTM2
