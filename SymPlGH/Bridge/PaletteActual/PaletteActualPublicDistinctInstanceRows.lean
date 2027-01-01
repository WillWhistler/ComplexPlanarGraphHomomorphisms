module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctScopeSeed
public import SymPlGH.Problem.Nonplanar.NonplanarCSPCandidateGrid
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.UnaryArithmetic

/-!
# Bare public CSP list to physical distinct-scope factor row

The source is the original unary-dimension raw CSP word. Its erased
certificate says the variable count is positive, every constraint is
well formed for the fixed language, and every scope has distinct
variable IDs. The standard TM2 writes one actual placed factor per
literal occurrence using only fixed physical compiler resources.

This is the ordered factor row. Closing its positive word and computing
the accumulated scalar are separate global steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

abbrev PaletteActualPublicDistinctInstanceRows.rawRowEncoding :=
  prodBitEncoding RawConstraint.bitEncoding unaryNatBitEncoding
open PaletteActualPublicDistinctInstanceRows

/-- The positive-width bare public source class; all certificates are
erased from the original `RawInstance.complexityBitEncoding`. -/
def PublicDistinctInstanceValid
    (L : WeightedLanguage F d) (code : RawInstance) : Prop :=
  0 < code.variableCount ∧
  code.WellFormed L.toIndexedArityFamily ∧
  ∀ item ∈ code.constraints, item.scope.Nodup

/-- Public CSP instances with distinct scopes valid for the language. -/
abbrev PublicDistinctInstanceInput
    (L : WeightedLanguage F d) :=
  {code : RawInstance // PublicDistinctInstanceValid L code}

/-- The bit encoding of `PublicDistinctInstanceInput L`. -/
noncomputable def publicDistinctInstanceInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicDistinctInstanceInput L) :=
  BitEncoding.restrict RawInstance.complexityBitEncoding _

/-- Source-paid printing of one `(constraint, n)` row per public
occurrence, where `n+1` is the declared global variable count. -/
noncomputable def publicDistinctRawRowProgram :
    Program RawInstance (List (RawConstraint × ℕ))
      RawInstance.complexityBitEncoding
      (listBitEncoding rawRowEncoding) := by
  let I := RawConstraint.bitEncoding
  let U := unaryNatBitEncoding
  let source := prodBitEncoding U (listBitEncoding I)
  let variableCount : Program RawInstance ℕ
      RawInstance.complexityBitEncoding U := by
    let raw : Program (ℕ × List RawConstraint) ℕ
        source U := projectFirst U (listBitEncoding I)
    exact {
      run code := code.variableCount
      outputSize := by
        apply PolynomialOutputSize.transport_encoding
          (inputMap := RawInstance.serialise)
          (function := fun code : RawInstance => code.variableCount)
          (raw := raw.outputSize)
        · intro _; rfl
        · intro _; rfl
      polytime := by
        apply PolytimeComputable.transport_encoding
          (inputMap := RawInstance.serialise)
          (function := fun code : RawInstance => code.variableCount)
          (raw := raw.polytime)
        · intro _; rfl
        · intro _; rfl }
  let n := predecessorUnary.comp variableCount
  let constraints := RawInstance.constraintListProgram
  let sourceRows := n.fanout constraints
  let entry := swapProduct U I
  exact (retainedWordRow entry).comp sourceRows

/-- The distinct raw row program lists the rows of the constraints. -/
@[simp] theorem publicDistinctRawRowProgram_run
    (code : RawInstance) :
    publicDistinctRawRowProgram.run code =
      code.constraints.map fun item =>
        (item, code.variableCount - 1) := by
  simp [publicDistinctRawRowProgram]

/-- Pointwise validity of a printed raw row, with no hidden palette
code or per-occurrence route certificate. -/
def PublicDistinctRawRowValid
    (L : WeightedLanguage F d)
    (row : RawConstraint × ℕ) : Prop :=
  (∀ value ∈ row.1.scope, value < row.2 + 1) ∧
  row.1.WellFormed L.toIndexedArityFamily (row.2 + 1) ∧
  row.1.scope.Nodup

omit [Field F] in
/-- Every distinct raw row of a source is valid. -/
theorem publicDistinctRawRowProgram_valid
    (L : WeightedLanguage F d)
    (source : PublicDistinctInstanceInput L) :
    ∀ row ∈ publicDistinctRawRowProgram.run source.val,
      PublicDistinctRawRowValid L row := by
  rw [publicDistinctRawRowProgram_run]
  intro row hrow
  obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨hpositive, hwell, hnodup⟩ := source.property
  have hwidth : source.val.variableCount - 1 + 1 =
      source.val.variableCount := by omega
  have hitemWell := hwell.constraintWellFormed item hitem
  exact ⟨by simpa only [hwidth] using hitemWell.variables_lt,
    by simpa only [hwidth] using hitemWell,
    hnodup item hitem⟩

def PublicDistinctRawRowValid.toNested
    {L : WeightedLanguage F d}
    (row : {row : RawConstraint × ℕ //
      PublicDistinctRawRowValid L row}) :
    PublicDistinctScopeInput L :=
  ⟨⟨row.val, row.property.1⟩,
    row.property.2.1, row.property.2.2⟩

/-- The two proof-erased subtype shapes have identical public bits. -/
noncomputable def publicDistinctRawRowToNestedProgram
    (L : WeightedLanguage F d) :
    Program
      {row : RawConstraint × ℕ // PublicDistinctRawRowValid L row}
      (PublicDistinctScopeInput L)
      (BitEncoding.restrict rawRowEncoding
        (PublicDistinctRawRowValid L))
      (publicDistinctScopeInputBitEncoding L) where
  run row := PublicDistinctRawRowValid.toNested row
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicDistinctRawRowValid L row} => row.val)
      (function := fun row =>
        PublicDistinctRawRowValid.toNested row)
      (raw := (Program.identity rawRowEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicDistinctRawRowValid L row} => row.val)
      (function := fun row =>
        PublicDistinctRawRowValid.toNested row)
      (raw := (Program.identity rawRowEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The certified input row read by the physical writer, in literal
constraint order.  Only the public raw row has an encoding payload. -/
noncomputable def publicDistinctInstanceCanonicalInputs
    (L : WeightedLanguage F d)
    (source : PublicDistinctInstanceInput L) :
    List (PublicDistinctScopeInput L) :=
  (listSubtypeOfForall (PublicDistinctRawRowValid L)
    (publicDistinctRawRowProgram.run source.val)
    (publicDistinctRawRowProgram_valid L source)).map
      PublicDistinctRawRowValid.toNested

/-- Source-paid proof-erased canonical row shared by the factor and
scalar writers. No physical gadget code is an input. -/
noncomputable def publicDistinctInstanceCanonicalInputsProgram
    (L : WeightedLanguage F d) :
    Program (PublicDistinctInstanceInput L)
      (List (PublicDistinctScopeInput L))
      (publicDistinctInstanceInputBitEncoding L)
      (listBitEncoding (publicDistinctScopeInputBitEncoding L)) := by
  let I := rawRowEncoding
  let P := PublicDistinctRawRowValid L
  let raw := publicDistinctRawRowProgram.restrictInput
    (predicate := PublicDistinctInstanceValid L)
  let certified := raw.certifyOutput
    (predicate := fun rows : List (RawConstraint × ℕ) =>
      ∀ row ∈ rows, P row)
    (publicDistinctRawRowProgram_valid L)
  let pointwise := (proofErasedForallListProgram P I).comp
    certified
  exact (mapFramedList
    (publicDistinctRawRowToNestedProgram L)).comp pointwise

omit [Field F] in
/-- `publicDistinctInstanceCanonicalInputsProgram` computes
    `publicDistinctInstanceCanonicalInputs`. -/
@[simp] theorem publicDistinctInstanceCanonicalInputsProgram_run
    (L : WeightedLanguage F d)
    (source : PublicDistinctInstanceInput L) :
    (publicDistinctInstanceCanonicalInputsProgram L).run source =
      publicDistinctInstanceCanonicalInputs L source := rfl

end SymPlGH.Bridge
