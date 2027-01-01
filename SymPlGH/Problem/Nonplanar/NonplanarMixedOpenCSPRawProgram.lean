module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPSelectiveMachine
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Fixed mixed-language OpenCSP raw printer

Ordinary rows retain their original labels and ordered scopes. A fixed
exceptional label is filtered from the source word and expanded by one
copy of the open witness per occurrence. The internal-variable blocks
are allocated only for exceptional rows, so their number and all
printed bytes are paid by the framed source list.
-/

@[expose] public section

namespace SymPlGH.Problem

open CSP
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev C_nonplanarMixedOpenCSPRawProgram := RawConstraint.bitEncoding
abbrev CList_nonplanarMixedOpenCSPRawProgram := listBitEncoding C_nonplanarMixedOpenCSPRawProgram
abbrev U_nonplanarMixedOpenCSPRawProgram := unaryNatBitEncoding
abbrev Fields_nonplanarMixedOpenCSPRawProgram := prodBitEncoding U_nonplanarMixedOpenCSPRawProgram CList_nonplanarMixedOpenCSPRawProgram

/-- Raw mixed substitution, with ordinary records first and the
exceptional witness blocks afterwards. The selected filter preserves
the source occurrence order within the exceptional block. -/
noncomputable def rawMixedOpenCSPCode
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity)
    (code : RawInstance) : RawInstance :=
  let selected := code.constraints.filter
    (fun item => item.label = chosen)
  { variableCount := code.variableCount +
      selected.length * Fintype.card W.Internal
    constraints :=
      code.constraints.filter (fun item => item.label ≠ chosen) ++
        rawOpenCSPConstraints W code.variableCount selected }

/-- The mixed open CSP code has the source variables plus one copy of the witness's internal
    variables for each constraint carrying the chosen label. -/
@[simp] theorem rawMixedOpenCSPCode_variableCount
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity)
    (code : RawInstance) :
    (rawMixedOpenCSPCode chosen W code).variableCount =
      code.variableCount +
        (code.constraints.filter
          (fun item => item.label = chosen)).length *
          Fintype.card W.Internal := rfl

/-- The constraints of the mixed open CSP code are the ordinary rows followed by the substituted
    witness rows. -/
@[simp] theorem rawMixedOpenCSPCode_constraints
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity)
    (code : RawInstance) :
    (rawMixedOpenCSPCode chosen W code).constraints =
      code.constraints.filter (fun item => item.label ≠ chosen) ++
        rawOpenCSPConstraints W code.variableCount
          (code.constraints.filter
            (fun item => item.label = chosen)) := rfl

/-- A standard-TM2 writer for the two serialised raw fields. -/
noncomputable def rawMixedOpenCSPFieldsProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity) :
    Program RawInstance (ℕ × List RawConstraint)
      RawInstance.complexityBitEncoding Fields_nonplanarMixedOpenCSPRawProgram := by
  let fields := rawGramSourceFieldsProgram
  let oldCount := (projectFirst U_nonplanarMixedOpenCSPRawProgram CList_nonplanarMixedOpenCSPRawProgram).comp fields
  let items := (projectSecond U_nonplanarMixedOpenCSPRawProgram CList_nonplanarMixedOpenCSPRawProgram).comp fields
  let selected := (rawConstraintLabelBlockProgram chosen).comp items
  let notEqual : Program Bool Bool boolBitEncoding boolBitEncoding :=
    ofFiniteDomain boolBitEncoding boolBitEncoding Bool.not
  let otherPredicate := notEqual.comp
    (equal.comp (RawConstraint.labelProgram.fanout
      (constant C_nonplanarMixedOpenCSPRawProgram natBitEncoding chosen)))
  let other := (filterFramedList otherPredicate).comp items
  let selectedCount := (framedListLengthUnary C_nonplanarMixedOpenCSPRawProgram).comp selected
  let internalCount : Program RawInstance ℕ
      RawInstance.complexityBitEncoding U_nonplanarMixedOpenCSPRawProgram :=
    constant RawInstance.complexityBitEncoding U_nonplanarMixedOpenCSPRawProgram
      (Fintype.card W.Internal)
  let total := addUnary.comp (oldCount.fanout
    (mulUnary.comp (selectedCount.fanout internalCount)))
  let generated := (rawOpenCSPConstraintsProgram W).comp
    (oldCount.fanout selected)
  let combined := (appendFramedList C_nonplanarMixedOpenCSPRawProgram).comp
    (other.fanout generated)
  exact total.fanout combined

/-- Running `rawMixedOpenCSPFieldsProgram` on `code` returns `(rawMixedOpenCSPCode chosen W
    code).serialise`. -/
@[simp] theorem rawMixedOpenCSPFieldsProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity)
    (code : RawInstance) :
    (rawMixedOpenCSPFieldsProgram chosen W).run code =
      (rawMixedOpenCSPCode chosen W code).serialise := by
  simp [rawMixedOpenCSPFieldsProgram, rawMixedOpenCSPCode,
    RawInstance.serialise]
  apply List.filter_congr
  intro item _
  rfl

/-- Standard-TM2 printer for the complete mixed raw code. -/
noncomputable def rawMixedOpenCSPCodeProgram
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity) :
    Program RawInstance RawInstance
      RawInstance.complexityBitEncoding
      RawInstance.complexityBitEncoding := by
  have hpoly : PolytimeComputable
      RawInstance.complexityBitEncoding
      RawInstance.complexityBitEncoding
      (rawMixedOpenCSPCode chosen W) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := rawMixedOpenCSPCode chosen W)
      (raw := (rawMixedOpenCSPFieldsProgram chosen W).polytime)
    · intro _
      rfl
    · intro code
      change Fields_nonplanarMixedOpenCSPRawProgram.encode
          ((rawMixedOpenCSPFieldsProgram chosen W).run code) =
        Fields_nonplanarMixedOpenCSPRawProgram.encode
          (rawMixedOpenCSPCode chosen W code).serialise
      rw [rawMixedOpenCSPFieldsProgram_run]
  exact Program.ofPolytime _ _ _ hpoly

/-- Running `rawMixedOpenCSPCodeProgram` on `code` returns `rawMixedOpenCSPCode chosen W code`. -/
@[simp] theorem rawMixedOpenCSPCodeProgram_run
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (chosen : ℕ) (W : OpenCSPWitness L arity)
    (code : RawInstance) :
    (rawMixedOpenCSPCodeProgram chosen W).run code =
      rawMixedOpenCSPCode chosen W code := rfl

end SymPlGH.Problem
