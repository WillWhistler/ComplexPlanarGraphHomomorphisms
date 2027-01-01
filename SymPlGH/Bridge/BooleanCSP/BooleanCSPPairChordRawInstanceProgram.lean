module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRowsProgram
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.EncodingTransport

/-!
# Costed numeric CSP writer for one binary pair occurrence

The program keeps the declared variable count and ordered old
constraints, then appends one fixed-label binary constraint with two
encoded variable indices. The output uses the full complexity word,
including the unary declared-variable count.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPairChordRawInstanceProgram := natBitEncoding
abbrev L_booleanCSPPairChordRawInstanceProgram := listBitEncoding N_booleanCSPPairChordRawInstanceProgram
abbrev U_booleanCSPPairChordRawInstanceProgram := unaryNatBitEncoding
abbrev C_booleanCSPPairChordRawInstanceProgram := RawConstraint.bitEncoding
abbrev CL_booleanCSPPairChordRawInstanceProgram := listBitEncoding C_booleanCSPPairChordRawInstanceProgram

/-- The program assembling a raw constraint from its label and arguments. -/
noncomputable def rawConstraintFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPPairChordRawInstanceProgram L_booleanCSPPairChordRawInstanceProgram) C_booleanCSPPairChordRawInstanceProgram where
  run := RawConstraint.deserialise
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPPairChordRawInstanceProgram L_booleanCSPPairChordRawInstanceProgram)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPPairChordRawInstanceProgram L_booleanCSPPairChordRawInstanceProgram)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The constraint program builds a raw constraint from its label and scope. -/
@[simp] theorem rawConstraintFromFieldsProgram_run (label : ℕ) (scope : List ℕ) :
    rawConstraintFromFieldsProgram.run (label, scope) =
      { label := label, scope := scope } := rfl

/-- The program assembling a raw instance from its variable count and constraints. -/
noncomputable def rawInstanceFromFieldsProgram :
    Program (ℕ × List RawConstraint) RawInstance
      (prodBitEncoding U_booleanCSPPairChordRawInstanceProgram CL_booleanCSPPairChordRawInstanceProgram) RawInstance.complexityBitEncoding where
  run := RawInstance.deserialise
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity (prodBitEncoding U_booleanCSPPairChordRawInstanceProgram CL_booleanCSPPairChordRawInstanceProgram)).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity (prodBitEncoding U_booleanCSPPairChordRawInstanceProgram CL_booleanCSPPairChordRawInstanceProgram)).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The fields program builds a raw instance from its variable count and constraints. -/
@[simp] theorem rawInstanceFromFieldsProgram_run
    (variableCount : ℕ) (constraints : List RawConstraint) :
    rawInstanceFromFieldsProgram.run (variableCount, constraints) =
      { variableCount := variableCount, constraints := constraints } := rfl

/-- The input of the raw instance writer: a raw instance and a variable pair. -/
abbrev PairChordRawInput := RawInstance × (ℕ × ℕ)
/-- The bit encoding of `PairChordRawInput`. -/
abbrev pairChordRawInputBitEncoding : BitEncoding PairChordRawInput :=
  prodBitEncoding RawInstance.complexityBitEncoding (prodBitEncoding N_booleanCSPPairChordRawInstanceProgram N_booleanCSPPairChordRawInstanceProgram)

/-- The program adding one binary pair constraint to a raw instance. -/
noncomputable def pairChordRawInstanceProgram (pairLabel : ℕ) :
    Program PairChordRawInput RawInstance
      pairChordRawInputBitEncoding RawInstance.complexityBitEncoding := by
  let B := RawInstance.complexityBitEncoding
  let NN := prodBitEncoding N_booleanCSPPairChordRawInstanceProgram N_booleanCSPPairChordRawInstanceProgram
  let I := pairChordRawInputBitEncoding
  let source : Program _ RawInstance I B := projectFirst B NN
  let indices : Program _ (ℕ × ℕ) I NN := projectSecond B NN
  let first : Program _ ℕ I N_booleanCSPPairChordRawInstanceProgram := (projectFirst N_booleanCSPPairChordRawInstanceProgram N_booleanCSPPairChordRawInstanceProgram).comp indices
  let second : Program _ ℕ I N_booleanCSPPairChordRawInstanceProgram := (projectSecond N_booleanCSPPairChordRawInstanceProgram N_booleanCSPPairChordRawInstanceProgram).comp indices
  let firstScope := (singletonFramedList N_booleanCSPPairChordRawInstanceProgram).comp first
  let secondScope := (singletonFramedList N_booleanCSPPairChordRawInstanceProgram).comp second
  let scope := (appendFramedList N_booleanCSPPairChordRawInstanceProgram).comp (firstScope.fanout secondScope)
  let label := constant I N_booleanCSPPairChordRawInstanceProgram pairLabel
  let item := rawConstraintFromFieldsProgram.comp (label.fanout scope)
  let items := (singletonFramedList C_booleanCSPPairChordRawInstanceProgram).comp item
  let old := RawInstance.constraintsFrameProgram.comp source
  let constraints := (appendFramedList C_booleanCSPPairChordRawInstanceProgram).comp (old.fanout items)
  let count := RawInstance.variableCountUnaryProgram.comp source
  exact rawInstanceFromFieldsProgram.comp (count.fanout constraints)

/-- The raw instance program appends the pair constraint on the two given variables. -/
@[simp] theorem pairChordRawInstanceProgram_run
    (pairLabel : ℕ) (code : RawInstance) (first second : ℕ) :
    (pairChordRawInstanceProgram pairLabel).run (code, (first, second)) =
      { variableCount := code.variableCount
        constraints := code.constraints ++
          [{ label := pairLabel, scope := [first, second] }] } := by
  simp [pairChordRawInstanceProgram]

end SymPlGH.Bridge
