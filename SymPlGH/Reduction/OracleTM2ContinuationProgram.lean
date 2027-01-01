module

public import SymPlGH.Reduction.OracleTM2ConfigurationEncoding
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Physical inspection of an oracle request label

The request table is finite control: it is compiled as a fixed encoded
lookup over the optional machine label. The resulting standard-TM2 program
returns the exact continuation of the oracle machine's current configuration.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- Fixed finite encoding of the machine-label alphabet. -/
noncomputable def labelBitEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding m.core.tm.Λ := by
  classical
  letI := m.core.tm.ΛFin
  exact finiteTypeBitEncoding m.core.tm.Λ

/-- A finite-control program computing the optional query continuation. -/
noncomputable def continuationProgram (m : OracleTM2) :
    Program m.Cfg (Option m.core.tm.Λ)
      (cfgBitEncoding m)
      (optionBitEncoding (labelBitEncoding m)) := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  let label := labelBitEncoding m
  let state := finiteTypeBitEncoding m.core.tm.σ
  let optionLabel := optionBitEncoding label
  let control := prodBitEncoding optionLabel state
  let fieldsEncoding := prodBitEncoding control (stackBitEncoding m)
  let raw : Program _ _ fieldsEncoding optionLabel :=
    (fixedFiniteValueTableProgram
      optionLabel optionLabel
      (Finset.univ.toList : List (Option m.core.tm.Λ))
      (fun current => current.bind m.request)
      none).comp
      ((projectFirst optionLabel state).comp
        (projectFirst control (stackBitEncoding m)))
  have raw_run
      (fields : (Option m.core.tm.Λ × m.core.tm.σ) ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k))) :
      raw.run fields = fields.1.1.bind m.request := by
    change (fixedFiniteValueTableProgram
      optionLabel optionLabel
      (Finset.univ.toList : List (Option m.core.tm.Λ))
      (fun current => current.bind m.request)
      none).run fields.1.1 = _
    exact fixedFiniteValueTableProgram_mem
      optionLabel optionLabel
      (Finset.univ.toList : List (Option m.core.tm.Λ))
      (fun current => current.bind m.request)
      none fields.1.1
      (Finset.mem_toList.mpr (Finset.mem_univ _))
  exact Program.ofPolytime
    (cfgBitEncoding m) optionLabel m.continuation
    (PolytimeComputable.transport_encoding
      (fun cfg => ((cfg.l, cfg.var), cfg.stk))
      m.continuation
      (by intro cfg; rfl)
      (by intro cfg; rw [raw_run]; rfl)
      raw.polytime)

/-- The continuation program computes the continuation of a configuration. -/
@[simp] theorem continuationProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    m.continuationProgram.run cfg = m.continuation cfg :=
  rfl

end PlanarHom.Complexity.OracleTM2
