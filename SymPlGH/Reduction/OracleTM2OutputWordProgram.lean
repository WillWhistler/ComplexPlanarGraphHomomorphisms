module

public import SymPlGH.Reduction.OracleTM2ReplayFuelProgram
public import SymPlGH.Reduction.OracleTM2StackReadProgram
public import SymPlGH.Reduction.OracleTM2StepInputProgram
public import SymPlGH.Complexity.Structured.BitListUnframe
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Product

/-!
# Physical readout of a fixed TM2 output stack

The complete configuration's dependent stack family is projected, its
designated output stack is selected, and the fixed output alphabet is
converted back to raw Boolean bits by a finite lookup and list unframer.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity.Structured

/-- Convert one selected finite-alphabet stack word to raw bits. -/
noncomputable def fixedStackWordProgram (m : OracleTM2)
    (k : m.core.tm.K)
    (alphabet : m.core.tm.Γ k ≃ Bool) :
    Program (List (m.core.tm.Γ k)) (List Bool)
      (listBitEncoding (symbolBitEncoding m k))
      bitstringEncoding := by
  classical
  letI := m.finiteAlphabet k
  let lookup := fixedFiniteValueTableProgram
    (symbolBitEncoding m k) boolBitEncoding
    (Finset.univ.toList : List (m.core.tm.Γ k))
    alphabet false
  exact unframeBoolList.comp (mapFramedList lookup)

/-- Running `m.fixedStackWordProgram` on `letters` returns `letters.map alphabet`. -/
@[simp] theorem fixedStackWordProgram_run (m : OracleTM2)
    (k : m.core.tm.K)
    (alphabet : m.core.tm.Γ k ≃ Bool)
    (letters : List (m.core.tm.Γ k)) :
    (m.fixedStackWordProgram k alphabet).run letters =
      letters.map alphabet := by
  classical
  letI := m.finiteAlphabet k
  let lookup := fixedFiniteValueTableProgram
    (symbolBitEncoding m k) boolBitEncoding
    (Finset.univ.toList : List (m.core.tm.Γ k))
    alphabet false
  change (unframeBoolList.comp (mapFramedList lookup)).run letters = _
  simp only [Program.comp_run, unframeBoolList_run,
    mapFramedList_run]
  apply List.map_congr_left
  intro letter _
  exact fixedFiniteValueTableProgram_mem
    (symbolBitEncoding m k) boolBitEncoding
    (Finset.univ.toList : List (m.core.tm.Γ k))
    alphabet false letter
    (Finset.mem_toList.mpr (Finset.mem_univ letter))

/-- Read every physical stack from a complete configuration. -/
noncomputable def configurationStacksProgram (m : OracleTM2) :
    Program m.Cfg
      ((k : m.core.tm.K) → List (m.core.tm.Γ k))
      (cfgBitEncoding m) (stackBitEncoding m) :=
  (projectSecond (stateBitEncoding m) (stackBitEncoding m)).comp
    m.statementPayloadProgram

/-- Running `m.configurationStacksProgram` on `cfg` returns `cfg.stk`. -/
@[simp] theorem configurationStacksProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    m.configurationStacksProgram.run cfg = cfg.stk := by
  rw [configurationStacksProgram]
  dsimp only [Program.comp, Program.transport,
    Function.comp]
  simp only [projectSecond_run,
    statementPayloadProgram_run]

/-- Read one fixed stack from the complete configuration and print its
raw Boolean interpretation. -/
noncomputable def configurationStackWordProgram (m : OracleTM2)
    (k : m.core.tm.K)
    (alphabet : m.core.tm.Γ k ≃ Bool) :
    Program m.Cfg (List Bool)
      (cfgBitEncoding m) bitstringEncoding :=
  (m.fixedStackWordProgram k alphabet).comp
    ((m.stackReadProgram k).comp
      m.configurationStacksProgram)

/-- Running `m.configurationStackWordProgram` on `cfg` returns `(cfg.stk k).map alphabet`. -/
@[simp] theorem configurationStackWordProgram_run
    (m : OracleTM2) (k : m.core.tm.K)
    (alphabet : m.core.tm.Γ k ≃ Bool)
    (cfg : m.Cfg) :
    (m.configurationStackWordProgram k alphabet).run cfg =
      (cfg.stk k).map alphabet := by
  simp [configurationStackWordProgram]

/-- Physical readout of the output stack declared by the original
standard TM2 machine. -/
noncomputable def outputWordProgram (m : OracleTM2) :
    Program m.Cfg (List Bool)
      (cfgBitEncoding m) bitstringEncoding :=
  m.configurationStackWordProgram
    m.core.tm.k₁ m.core.outputAlphabet

/-- Running `m.outputWordProgram` on `cfg` returns `(cfg.stk m.core.tm.k₁).map
    m.core.outputAlphabet`. -/
@[simp] theorem outputWordProgram_run (m : OracleTM2)
    (cfg : m.Cfg) :
    m.outputWordProgram.run cfg =
      (cfg.stk m.core.tm.k₁).map m.core.outputAlphabet := by
  simp [outputWordProgram]

/-- The physical output reader recovers the exact raw word represented
by mathlib's final-configuration convention. -/
theorem outputWordProgram_final (m : OracleTM2)
    (output : List Bool) :
    m.outputWordProgram.run (m.final output) = output := by
  rw [outputWordProgram_run]
  simp [OracleTM2.final, Turing.haltList]

end PlanarHom.Complexity.OracleTM2
