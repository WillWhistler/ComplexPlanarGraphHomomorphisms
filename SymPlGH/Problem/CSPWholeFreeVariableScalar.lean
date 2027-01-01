module

public import SymPlGH.Bridge.Group.GroupActualAnnularFreeVariableFactor
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import Mathlib.Tactic

/-!
# Free-variable scalar for a complete weighted CSP code

The ordered scopes of all constraint occurrences are flattened before
counting represented variables. A variable missing from the complete
instance contributes one domain-cardinality factor. The factor is
computed from the public unary variable bound and the physical scope
frames in a fixed exact field presentation.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open scoped Classical BigOperators
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Statement

abbrev N_cSPWholeFreeVariableScalar := natBitEncoding
abbrev L_cSPWholeFreeVariableScalar := listBitEncoding N_cSPWholeFreeVariableScalar
abbrev U_cSPWholeFreeVariableScalar := unaryNatBitEncoding
abbrev CSPWholeFreeVariableScalar.C := RawConstraint.bitEncoding
open CSPWholeFreeVariableScalar
abbrev CSPWholeFreeVariableScalar.CL := listBitEncoding C
private abbrev Fields := prodBitEncoding U_cSPWholeFreeVariableScalar CL

/-- Read all constraint scopes in occurrence order, retaining repeated
variable IDs. -/
def RawInstance.scopeOccurrenceRow (code : RawInstance) : List ℕ :=
  code.constraints.flatMap RawConstraint.scope

/-- Extract the unary declared-variable count from the public CSP code. -/
noncomputable def RawInstance.variableCountUnaryProgram :
    Program RawInstance ℕ RawInstance.complexityBitEncoding U_cSPWholeFreeVariableScalar where
  run code := code.variableCount
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.variableCount)
      (raw := (projectFirst U_cSPWholeFreeVariableScalar CL).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.variableCount)
      (raw := (projectFirst U_cSPWholeFreeVariableScalar CL).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The unary variable-count program reads the variable count of a raw instance. -/
@[simp] theorem RawInstance.variableCountUnaryProgram_run
    (code : RawInstance) :
    RawInstance.variableCountUnaryProgram.run code =
      code.variableCount := rfl

/-- Extract the ordered constraint frames from the public CSP code. -/
noncomputable def RawInstance.constraintsFrameProgram :
    Program RawInstance (List RawConstraint)
      RawInstance.complexityBitEncoding CL where
  run code := code.constraints
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := (projectSecond U_cSPWholeFreeVariableScalar CL).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := fun code : RawInstance => code.constraints)
      (raw := (projectSecond U_cSPWholeFreeVariableScalar CL).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The constraints frame program reads the constraints of a raw instance. -/
@[simp] theorem RawInstance.constraintsFrameProgram_run
    (code : RawInstance) :
    RawInstance.constraintsFrameProgram.run code =
      code.constraints := rfl

/-- Print the complete flattened scope row from physical constraint
records. -/
noncomputable def RawInstance.scopeOccurrenceRowProgram :
    Program RawInstance (List ℕ)
      RawInstance.complexityBitEncoding L_cSPWholeFreeVariableScalar :=
  (flattenFramedList N_cSPWholeFreeVariableScalar).comp
    ((mapFramedList RawConstraint.scopeProgram).comp
      RawInstance.constraintsFrameProgram)

/-- The scope occurrence program lists the occurrences of each variable. -/
@[simp] theorem RawInstance.scopeOccurrenceRowProgram_run
    (code : RawInstance) :
    RawInstance.scopeOccurrenceRowProgram.run code =
      code.scopeOccurrenceRow := by
  change (code.constraints.map fun item => item.scope).flatten =
    code.constraints.flatMap RawConstraint.scope
  simp [List.flatMap_def]

/-- Pair the complete scope row with the declared unary variable bound. -/
noncomputable def RawInstance.wholeScopePacketProgram :
    Program RawInstance (List ℕ × ℕ)
      RawInstance.complexityBitEncoding
      (prodBitEncoding L_cSPWholeFreeVariableScalar U_cSPWholeFreeVariableScalar) :=
  RawInstance.scopeOccurrenceRowProgram.fanout
    RawInstance.variableCountUnaryProgram

/-- The scope packet program pairs the scope occurrences with the variable count. -/
@[simp] theorem RawInstance.wholeScopePacketProgram_run
    (code : RawInstance) :
    RawInstance.wholeScopePacketProgram.run code =
      (code.scopeOccurrenceRow, code.variableCount) := rfl

/-- Count variables absent from every constraint scope, in unary. -/
noncomputable def RawInstance.wholeFreeVariableCountProgram :
    Program RawInstance ℕ
      RawInstance.complexityBitEncoding U_cSPWholeFreeVariableScalar :=
  SymPlGH.Bridge.freeVariableCountUnaryProgram.comp
    (RawInstance.variableCountUnaryProgram.fanout
      (variableLabelActiveCountUnaryProgram.comp
        RawInstance.wholeScopePacketProgram))

/-- The free variable count is the number of inactive variables. -/
@[simp] theorem RawInstance.wholeFreeVariableCountProgram_run
    (code : RawInstance) :
    RawInstance.wholeFreeVariableCountProgram.run code =
      code.variableCount -
        variableLabelActiveCountUnaryProgram.run
          (code.scopeOccurrenceRow, code.variableCount) := by
  simp [RawInstance.wholeFreeVariableCountProgram]

/-- Exact free-variable correction in a supplied fixed field. -/
noncomputable def RawInstance.wholeFreeVariableScalarProgram
    {d : ℕ} (P : Presentation d) :
    Program RawInstance P.K
      RawInstance.complexityBitEncoding P.bitEncoding :=
  (SymPlGH.Bridge.numericIncidenceFreeScalarProgram P).comp
    RawInstance.wholeScopePacketProgram

/-- The free variable scalar is `d` to the number of inactive variables. -/
@[simp] theorem RawInstance.wholeFreeVariableScalarProgram_run
    {d : ℕ} (P : Presentation d) (code : RawInstance) :
    (RawInstance.wholeFreeVariableScalarProgram P).run code =
      (d : P.K) ^
        (code.variableCount -
          variableLabelActiveCountUnaryProgram.run
            (code.scopeOccurrenceRow, code.variableCount)) := by
  simp [RawInstance.wholeFreeVariableScalarProgram]

/-- Multiply a supplied active-variable answer by the exact
complete-instance free-variable scalar. The answer has the fixed
presentation's public field encoding. -/
noncomputable def RawInstance.wholeFreeVariableCorrectionProgram
    {d : ℕ} (P : Presentation d) :
    Program (RawInstance × P.K) P.K
      (prodBitEncoding RawInstance.complexityBitEncoding
        P.bitEncoding) P.bitEncoding := by
  let Input := prodBitEncoding
    RawInstance.complexityBitEncoding P.bitEncoding
  let source : Program (RawInstance × P.K) RawInstance
      Input RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding P.bitEncoding
  let answer : Program (RawInstance × P.K) P.K
      Input P.bitEncoding :=
    projectSecond RawInstance.complexityBitEncoding P.bitEncoding
  exact P.multiplicationProgram.comp
    (((RawInstance.wholeFreeVariableScalarProgram P).comp source).fanout
      answer)

/-- The correction program multiplies the active answer by the free variable scalar. -/
@[simp] theorem RawInstance.wholeFreeVariableCorrectionProgram_run
    {d : ℕ} (P : Presentation d)
    (code : RawInstance) (activeAnswer : P.K) :
    (RawInstance.wholeFreeVariableCorrectionProgram P).run
      (code, activeAnswer) =
      (d : P.K) ^
        (code.variableCount -
          variableLabelActiveCountUnaryProgram.run
            (code.scopeOccurrenceRow, code.variableCount)) *
        activeAnswer := by
  simp [RawInstance.wholeFreeVariableCorrectionProgram]

end SymPlGH.Problem.CSP
