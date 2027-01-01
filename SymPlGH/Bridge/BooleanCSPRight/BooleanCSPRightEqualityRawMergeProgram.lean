module

public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawMergeLanguage
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Problem.CSPMalTsevPaletteAdapterProgram
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Paid numeric right-equality variable fusion

The input supplies the selected equality occurrence and its two
variable IDs in canonical binary. One framed-list scan erases the
selected constraint. Retained-context scans redirect every occurrence
of the second variable to the first, preserving the other ordered
row fields. The output retains the original variable count.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem.CSP
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPRightEqualityRawMergeProgram := natBitEncoding
abbrev U_booleanCSPRightEqualityRawMergeProgram := unaryNatBitEncoding
abbrev E_booleanCSPRightEqualityRawMergeProgram := prodBitEncoding N_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram
abbrev BooleanCSPRightEqualityRawMergeProgram.Q := prodBitEncoding N_booleanCSPRightEqualityRawMergeProgram E_booleanCSPRightEqualityRawMergeProgram
open BooleanCSPRightEqualityRawMergeProgram
abbrev BooleanCSPRightEqualityRawMergeProgram.LN := listBitEncoding N_booleanCSPRightEqualityRawMergeProgram
abbrev C_booleanCSPRightEqualityRawMergeProgram := RawConstraint.bitEncoding
abbrev BooleanCSPRightEqualityRawMergeProgram.LC := listBitEncoding C_booleanCSPRightEqualityRawMergeProgram
abbrev BooleanCSPRightEqualityRawMergeProgram.Raw := RawInstance.complexityBitEncoding
abbrev BooleanCSPRightEqualityRawMergeProgram.In := prodBitEncoding Q Raw

/-- One dynamic numeric variable substitution, paid by canonical
binary equality and a Boolean selector. -/
noncomputable def rightEqualityRedirectCellProgram :
    Program ((ℕ × ℕ) × ℕ) ℕ (prodBitEncoding E_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram) N_booleanCSPRightEqualityRawMergeProgram := by
  let parameters := projectFirst E_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram
  let value := projectSecond E_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram
  let first := (projectFirst N_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram).comp parameters
  let second := (projectSecond N_booleanCSPRightEqualityRawMergeProgram N_booleanCSPRightEqualityRawMergeProgram).comp parameters
  let matched := equal.comp (value.fanout second)
  exact (selectByBool N_booleanCSPRightEqualityRawMergeProgram).comp
    (matched.fanout (first.fanout value))

/-- The redirect cell program replaces `second` by `first`. -/
@[simp] theorem rightEqualityRedirectCellProgram_run
    (first second value : ℕ) :
    rightEqualityRedirectCellProgram.run ((first, second), value) =
      if value = second then first else value := by
  simp [rightEqualityRedirectCellProgram]

/-- A retained pair of numeric endpoints is shared across all ports
of one ordered scope. -/
noncomputable def rightEqualityRedirectScopeProgram :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      (prodBitEncoding E_booleanCSPRightEqualityRawMergeProgram LN) LN :=
  retainedWordRow rightEqualityRedirectCellProgram

/-- The redirect scope program replaces `second` by `first` throughout a scope. -/
@[simp] theorem rightEqualityRedirectScopeProgram_run
    (first second : ℕ) (scope : List ℕ) :
    rightEqualityRedirectScopeProgram.run ((first, second), scope) =
      scope.map (fun value => if value = second then first else value) := by
  simp [rightEqualityRedirectScopeProgram]

noncomputable def rightEqualityRawRowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPRightEqualityRawMergeProgram LN) C_booleanCSPRightEqualityRawMergeProgram := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPRightEqualityRawMergeProgram LN) C_booleanCSPRightEqualityRawMergeProgram
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPRightEqualityRawMergeProgram LN)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

/-- The selected endpoints are retained while one source right row
is relabelled at every scope position. -/
noncomputable def rightEqualityRedirectRowProgram :
    Program ((ℕ × ℕ) × RawConstraint) RawConstraint
      (prodBitEncoding E_booleanCSPRightEqualityRawMergeProgram C_booleanCSPRightEqualityRawMergeProgram) C_booleanCSPRightEqualityRawMergeProgram := by
  let row := projectSecond E_booleanCSPRightEqualityRawMergeProgram C_booleanCSPRightEqualityRawMergeProgram
  let parameters := projectFirst E_booleanCSPRightEqualityRawMergeProgram C_booleanCSPRightEqualityRawMergeProgram
  let label := RawConstraint.labelProgram.comp row
  let scope := rightEqualityRedirectScopeProgram.comp
    (parameters.fanout (RawConstraint.scopeProgram.comp row))
  exact rightEqualityRawRowFromFieldsProgram.comp
    (label.fanout scope)

/-- The redirect row program redirects the variable `second` to `first` in a row. -/
@[simp] theorem rightEqualityRedirectRowProgram_run
    (first second : ℕ) (row : RawConstraint) :
    rightEqualityRedirectRowProgram.run ((first, second), row) =
      row.redirectVariable first second := by
  simp [rightEqualityRedirectRowProgram,
    rightEqualityRawRowFromFieldsProgram,
    RawConstraint.deserialise, RawConstraint.redirectVariable]

/-- The numeric writer's total result, including out-of-range
selected indices. The checked source calls it with a bounded index. -/
def rightEqualityRawMerge
    (selected first second : ℕ) (code : RawInstance) : RawInstance where
  variableCount := code.variableCount
  constraints :=
    (code.constraints.eraseIdx selected).map
      (fun row => row.redirectVariable first second)

/-- The complete numeric writer is a standard-TM2 program on the
canonical raw instance and three canonical binary control fields. -/
noncomputable def rightEqualityRawMergeProgram :
    Program ((ℕ × (ℕ × ℕ)) × RawInstance) RawInstance In Raw := by
  let controls := projectFirst Q Raw
  let code := projectSecond Q Raw
  let selected := (projectFirst N_booleanCSPRightEqualityRawMergeProgram E_booleanCSPRightEqualityRawMergeProgram).comp controls
  let endpoints := (projectSecond N_booleanCSPRightEqualityRawMergeProgram E_booleanCSPRightEqualityRawMergeProgram).comp controls
  let rows := RawInstance.constraintsFrameProgram.comp code
  let erased := (projectSecond (optionBitEncoding C_booleanCSPRightEqualityRawMergeProgram) LC).comp
    ((selectEraseFramedList C_booleanCSPRightEqualityRawMergeProgram).comp (selected.fanout rows))
  let redirected := (retainedWordRow rightEqualityRedirectRowProgram).comp
    (endpoints.fanout erased)
  let variableCount := RawInstance.variableCountUnaryProgram.comp code
  let fields := variableCount.fanout redirected
  have hpoly : PolytimeComputable (prodBitEncoding U_booleanCSPRightEqualityRawMergeProgram LC) Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity (prodBitEncoding U_booleanCSPRightEqualityRawMergeProgram LC)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact (Program.ofPolytime _ _ RawInstance.deserialise hpoly).comp fields

/-- The raw merge program merges the two variables of a selected equality. -/
@[simp] theorem rightEqualityRawMergeProgram_run
    (selected first second : ℕ) (code : RawInstance) :
    rightEqualityRawMergeProgram.run
      ((selected, (first, second)), code) =
        rightEqualityRawMerge selected first second code := by
  apply RawInstance.ext
  · simp [rightEqualityRawMergeProgram, rightEqualityRawMerge,
      RawInstance.deserialise]
  · simp [rightEqualityRawMergeProgram, rightEqualityRawMerge,
      RawInstance.deserialise]

/-- At bounded source indices the paid numeric result is literally
the checked retained-slot merge used by the value theorem. -/
theorem rightEqualityRawMergeProgram_checked
    (code : RawInstance)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount) :
    rightEqualityRawMergeProgram.run
      ((selected.val, (first.val, second.val)), code) =
        code.eraseEqualityKeepSlot selected first second := by
  rw [rightEqualityRawMergeProgram_run]
  rfl

/-- The paid numeric program removes a foreign right equality with
the exact retained-slot scalar. Language agreement is needed only on
the surviving original rows. -/
theorem rightEqualityRawMergeProgram_partitionFunction_changeLanguage
    {K : Type} [CommSemiring K]
    (foreign original : WeightedLanguage K 2)
    (code : RawInstance)
    (hforeign : code.WellFormed foreign.toIndexedArityFamily)
    (selected : Fin code.constraints.length)
    (first second : Fin code.variableCount)
    (hne : first ≠ second)
    (hsurvivor : ∀ item ∈ code.constraints.eraseIdx selected.val,
      item.WellFormed original.toIndexedArityFamily code.variableCount)
    (hsame : ∀ item ∈ code.constraints.eraseIdx selected.val,
      ∀ assignment : Fin code.variableCount → Fin 2,
        item.weightAt original code.variableCount assignment =
          item.weightAt foreign code.variableCount assignment)
    (hselected : ∀ assignment : Fin code.variableCount → Fin 2,
      (code.constraints.get selected).weightAt foreign
          code.variableCount assignment =
        (if assignment first = assignment second then 1 else 0 : K)) :
    ((rightEqualityRawMergeProgram.run
        ((selected.val, (first.val, second.val)), code)).denoteWeighted original
      (by
        rw [rightEqualityRawMergeProgram_checked]
        exact code.eraseEqualityKeepSlot_wellFormed
          original.toIndexedArityFamily selected first second hsurvivor)).partitionFunction =
      (2 : K) * (code.denoteWeighted foreign hforeign).partitionFunction := by
  simpa only [rightEqualityRawMergeProgram_checked] using
    code.eraseEqualityKeepSlot_partitionFunction_changeLanguage
      foreign original hforeign selected first second hne
      hsurvivor hsame hselected

end SymPlGH.Bridge
