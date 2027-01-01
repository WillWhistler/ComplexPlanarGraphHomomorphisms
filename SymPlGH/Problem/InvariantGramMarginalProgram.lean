module

public import SymPlGH.Problem.InvariantGramMarginalRaw
public import SymPlGH.Problem.CSPFirstScopeProgram
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.OfPolytime

/-!
# Source-paid printer for first-coordinate marginal expansion

The printer retains the unary source-variable count, numbers each
constraint occurrence from its physical list position, prepends its
private variable, and writes the expanded checked CSP code.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev InvariantGramMarginalProgram.N := natBitEncoding
open InvariantGramMarginalProgram
abbrev InvariantGramMarginalProgram.U := unaryNatBitEncoding
abbrev InvariantGramMarginalProgram.C := RawConstraint.bitEncoding
abbrev InvariantGramMarginalProgram.CList := listBitEncoding C
abbrev InvariantGramMarginalProgram.RawSource := RawInstance.complexityBitEncoding
abbrev InvariantGramMarginalProgram.RawFields := prodBitEncoding U CList
abbrev InvariantGramMarginalProgram.EntryInput := prodBitEncoding U (prodBitEncoding N C)

/-- The raw occurrence emitted at one physical list position. -/
def rawMarginalExpandedConstraint
    (oldCount position : ℕ) (item : RawConstraint) :
    RawConstraint :=
  { label := 0
    scope := (oldCount + position) :: item.scope }

/-- Costed local printer for one numbered raw occurrence. -/
noncomputable def rawMarginalExpandedConstraintProgram :
    Program (ℕ × (ℕ × RawConstraint)) RawConstraint
      EntryInput C := by
  let oldCountProgram := projectFirst U (prodBitEncoding N C)
  let entry := projectSecond U (prodBitEncoding N C)
  let positionProgram := (projectFirst N C).comp entry
  let itemProgram := (projectSecond N C).comp entry
  let fresh := add.comp
    ((unaryToBinary.comp oldCountProgram).fanout positionProgram)
  let freshList := (singletonFramedList N).comp fresh
  let scope := RawConstraint.scopeProgram.comp itemProgram
  let newScope := (appendFramedList N).comp (freshList.fanout scope)
  let fields := (constant EntryInput N 0).fanout newScope
  have hpoly : PolytimeComputable EntryInput C
      (fun input : ℕ × (ℕ × RawConstraint) =>
        rawMarginalExpandedConstraint input.1 input.2.1 input.2.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := fun input : ℕ × (ℕ × RawConstraint) =>
        rawMarginalExpandedConstraint input.1 input.2.1 input.2.2)
      (raw := fields.polytime)
    · intro _; rfl
    · rintro ⟨oldCount, position, item⟩
      change (prodBitEncoding N (listBitEncoding N)).encode
          (fields.run (oldCount, (position, item))) =
        C.encode (rawMarginalExpandedConstraint oldCount position item)
      simp [fields, newScope, freshList, fresh, scope,
        oldCountProgram, entry, positionProgram, itemProgram,
        rawMarginalExpandedConstraint]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The expanded constraint program returns the marginal expansion of `item` at `position` with
    `oldCount` old variables. -/
@[simp] theorem rawMarginalExpandedConstraintProgram_run
    (oldCount position : ℕ) (item : RawConstraint) :
    rawMarginalExpandedConstraintProgram.run
        (oldCount, (position, item)) =
      rawMarginalExpandedConstraint oldCount position item := rfl

/-- The raw occurrence row, preserving the input occurrence order. -/
def rawMarginalExpandedConstraints
    (oldCount : ℕ) (items : List RawConstraint) :
    List RawConstraint :=
  items.mapIdx fun position item =>
    rawMarginalExpandedConstraint oldCount position item

/-- Costed indexed map over the physical source occurrence row. -/
noncomputable def rawMarginalExpandedConstraintsProgram :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U CList) CList :=
  indexedRetainedWordRow rawMarginalExpandedConstraintProgram

/-- `rawMarginalExpandedConstraintsProgram` computes `rawMarginalExpandedConstraints`. -/
@[simp] theorem rawMarginalExpandedConstraintsProgram_run
    (oldCount : ℕ) (items : List RawConstraint) :
    rawMarginalExpandedConstraintsProgram.run (oldCount, items) =
      rawMarginalExpandedConstraints oldCount items := by
  simp [rawMarginalExpandedConstraintsProgram,
    rawMarginalExpandedConstraints]

/-- Parse a raw CSP word into its unary variable count and framed
occurrence list. -/
noncomputable def rawMarginalSourceFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields := by
  have hpoly : PolytimeComputable RawSource RawFields
      RawInstance.serialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawInstance.serialise)
      (function := RawInstance.serialise)
      (raw := (Program.identity RawFields).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- The program returns the variable count and the constraints of the raw source. -/
@[simp] theorem rawMarginalSourceFieldsProgram_run
    (raw : RawInstance) :
    rawMarginalSourceFieldsProgram.run raw =
      (raw.variableCount, raw.constraints) := rfl

/-- The physical raw writer with unary variable count and indexed
expanded occurrence row. -/
noncomputable def rawMarginalExpandedFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource RawFields := by
  let fields := rawMarginalSourceFieldsProgram
  let oldCount := (projectFirst U CList).comp fields
  let items := (projectSecond U CList).comp fields
  let occurrenceCount := (framedListLengthUnary C).comp items
  let newCount := addUnary.comp (oldCount.fanout occurrenceCount)
  let newItems := rawMarginalExpandedConstraintsProgram.comp
    (oldCount.fanout items)
  exact newCount.fanout newItems

/-- The fields program adds one marginal vertex per constraint and expands every constraint. -/
@[simp] theorem rawMarginalExpandedFieldsProgram_run
    (raw : RawInstance) :
    rawMarginalExpandedFieldsProgram.run raw =
      (raw.variableCount + raw.constraints.length,
        rawMarginalExpandedConstraints raw.variableCount
          raw.constraints) := by
  simp [rawMarginalExpandedFieldsProgram]

/-- The raw printer writes exactly the numbered expansion's fields. -/
theorem rawMarginalExpandedFieldsProgram_eq_expand
    (raw : RawInstance) :
    rawMarginalExpandedFieldsProgram.run raw =
      raw.expandMarginal.serialise := by
  rw [rawMarginalExpandedFieldsProgram_run]
  simp [RawInstance.expandMarginal,
    RawInstance.serialise, rawMarginalExpandedConstraints,
    List.mapIdx_eq_ofFn, rawMarginalExpandedConstraint,
    RawInstance.constraintAt, Encoding.Table.entry]

/-- Checked source and target code types for one fixed table. -/
abbrev MarginalCheckedCode {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K) :=
  RawInstance.CheckedInstance
    (marginalOneLanguage f).toIndexedArityFamily

/-- Checked instances of the original language of a function. -/
abbrev OriginalCheckedCode {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K) :=
  RawInstance.CheckedInstance
    (originalOneLanguage f).toIndexedArityFamily

/-- Check the expansion using the source's verified scope bounds. -/
def expandMarginalChecked {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (source : MarginalCheckedCode f) : OriginalCheckedCode f :=
  ⟨source.val.expandMarginal,
    source.val.expandMarginal_wellFormed f source.property⟩

/-- Standard-TM2 printer from the checked marginal language to the
checked original-table language. -/
noncomputable def expandMarginalCheckedProgram
    {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K) :
    Program (MarginalCheckedCode f) (OriginalCheckedCode f)
      (RawInstance.checkedComplexityBitEncoding
        (marginalOneLanguage f).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (originalOneLanguage f).toIndexedArityFamily) := by
  have hpoly : PolytimeComputable
      (RawInstance.checkedComplexityBitEncoding
        (marginalOneLanguage f).toIndexedArityFamily)
      (RawInstance.checkedComplexityBitEncoding
        (originalOneLanguage f).toIndexedArityFamily)
      (expandMarginalChecked f) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun source : MarginalCheckedCode f => source.val)
      (function := expandMarginalChecked f)
      (raw := rawMarginalExpandedFieldsProgram.polytime)
    · intro _; rfl
    · intro source
      change RawFields.encode
          (rawMarginalExpandedFieldsProgram.run source.val) =
        RawFields.encode source.val.expandMarginal.serialise
      rw [rawMarginalExpandedFieldsProgram_eq_expand]
  exact Program.ofPolytime _ _ _ hpoly

/-- `expandMarginalCheckedProgram` computes `expandMarginalChecked`. -/
@[simp] theorem expandMarginalCheckedProgram_run
    {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (source : MarginalCheckedCode f) :
    (expandMarginalCheckedProgram f).run source =
      expandMarginalChecked f source := rfl

end SymPlGH.Problem.CSP
