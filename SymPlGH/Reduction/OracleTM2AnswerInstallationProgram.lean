module

public import SymPlGH.Reduction.OracleTM2AnswerTableProgram
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.Product
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Physical installation of an oracle answer

Given a complete configuration, its declared continuation label, and the
raw Boolean answer, this program writes the exact resumed configuration.
It updates the answer stack, preserves all other stacks and the control
state, and changes the label to the supplied continuation.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The product input codec for one answer-installation step. -/
noncomputable def answerInstallationInputEncoding (m : OracleTM2) :
    SymPlGH.BitEncoding
      (m.Cfg × (m.core.tm.Λ × List Bool)) := by
  classical
  letI := m.core.tm.ΛFin
  exact prodBitEncoding (cfgBitEncoding m)
    (prodBitEncoding (finiteTypeBitEncoding m.core.tm.Λ)
      bitstringEncoding)

/-- An actual standard-TM2 polynomial-time program installing an answer
and resuming at the supplied finite-control label. -/
noncomputable def answerInstallationProgram (m : OracleTM2) :
    Program
      (m.Cfg × (m.core.tm.Λ × List Bool)) m.Cfg
      (answerInstallationInputEncoding m)
      (cfgBitEncoding m) := by
  classical
  letI := m.core.tm.ΛFin
  letI := m.core.tm.σFin
  let label := finiteTypeBitEncoding m.core.tm.Λ
  let state := finiteTypeBitEncoding m.core.tm.σ
  let optionLabel := optionBitEncoding label
  let control := prodBitEncoding optionLabel state
  let stackFamily := stackBitEncoding m
  let fields := prodBitEncoding control stackFamily
  let response := prodBitEncoding label bitstringEncoding
  let input := prodBitEncoding fields response
  let oldFields : Program _ _ input fields :=
    projectFirst fields response
  let incoming : Program _ _ input response :=
    projectSecond fields response
  let oldControl : Program _ _ input control :=
    (projectFirst control stackFamily).comp oldFields
  let oldStacks : Program _ _ input stackFamily :=
    (projectSecond control stackFamily).comp oldFields
  let oldState : Program _ _ input state :=
    (projectSecond optionLabel state).comp oldControl
  let nextLabel : Program _ _ input label :=
    (projectFirst label bitstringEncoding).comp incoming
  let answerBits : Program _ _ input bitstringEncoding :=
    (projectSecond label bitstringEncoding).comp incoming
  let nextOption : Program _ _ input optionLabel :=
    (optionSome label).comp nextLabel
  let newControl : Program _ _ input control :=
    nextOption.fanout oldState
  let newStacks : Program _ _ input stackFamily :=
    m.answerStacksProgram.comp (oldStacks.fanout answerBits)
  let raw : Program _ _ input fields :=
    newControl.fanout newStacks
  let inputMap :
      (m.Cfg × (m.core.tm.Λ × List Bool)) →
      ((Option m.core.tm.Λ × m.core.tm.σ) ×
        ((k : m.core.tm.K) → List (m.core.tm.Γ k))) ×
        (m.core.tm.Λ × List Bool) :=
    fun pair => (((pair.1.l, pair.1.var), pair.1.stk), pair.2)
  have input_encode
      (pair : m.Cfg × (m.core.tm.Λ × List Bool)) :
      input.encode (inputMap pair) =
        (answerInstallationInputEncoding m).encode pair := rfl
  have output_encode
      (pair : m.Cfg × (m.core.tm.Λ × List Bool)) :
      fields.encode (raw.run (inputMap pair)) =
        (cfgBitEncoding m).encode
          (m.answerCfg (fun _ => pair.2.2) pair.1 pair.2.1) := by
    simp [raw, newControl, newStacks, oldFields, incoming,
      oldControl, oldStacks, oldState, nextLabel, answerBits,
      nextOption, inputMap, answerCfg]
    rfl
  exact Program.ofPolytime
    (answerInstallationInputEncoding m) (cfgBitEncoding m)
    (fun pair => m.answerCfg
      (fun _ => pair.2.2) pair.1 pair.2.1)
    (PolytimeComputable.transport_encoding
      inputMap
      (fun pair => m.answerCfg
        (fun _ => pair.2.2) pair.1 pair.2.1)
      input_encode output_encode raw.polytime)

/-- The installation program computes the configuration with the answer installed. -/
@[simp] theorem answerInstallationProgram_run (m : OracleTM2)
    (cfg : m.Cfg) (next : m.core.tm.Λ)
    (bits : List Bool) :
    m.answerInstallationProgram.run (cfg, (next, bits)) =
      m.answerCfg (fun _ => bits) cfg next :=
  rfl

end PlanarHom.Complexity.OracleTM2
