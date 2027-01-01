module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPPlacedScalarProgram
public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalWord
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceTrace
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctInstanceRows
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall

/-!
# Source-paid scalar row for all positive-width CSP scopes

The public row writer prints every constraint with the
declared unary cable width. Erasing the well-formedness certificate
gives the same input expected by the placed-constraint scalar machine.
A framed map then prints all exact field corrections, including those
for repeated variable occurrences. No gadget bytes enter this input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

abbrev PaletteActualFixedCSPGeneralScalarRow.rawRowEncoding :=
  prodBitEncoding RawConstraint.bitEncoding unaryNatBitEncoding
open PaletteActualFixedCSPGeneralScalarRow

/-- The bare public source class without any distinct-scope
restriction. Positive width is needed for the `n+1` cable printer. -/
def PublicGeneralInstanceValid
    (L : WeightedLanguage F d) (code : RawInstance) : Prop :=
  0 < code.variableCount ∧
  code.WellFormed L.toIndexedArityFamily

/-- Public CSP instances valid for the language with positive-width scopes. -/
abbrev PublicGeneralInstanceInput
    (L : WeightedLanguage F d) :=
  {code : RawInstance // PublicGeneralInstanceValid L code}

/-- The bit encoding of `PublicGeneralInstanceInput L`. -/
noncomputable def publicGeneralInstanceInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicGeneralInstanceInput L) :=
  BitEncoding.restrict RawInstance.complexityBitEncoding _

/-- A row is valid: its scope values are below the bound and its label is in the language. -/
def PublicGeneralRawRowValid
    (L : WeightedLanguage F d)
    (row : RawConstraint × ℕ) : Prop :=
  (∀ value ∈ row.1.scope, value < row.2 + 1) ∧
  row.1.WellFormed L.toIndexedArityFamily (row.2 + 1)

omit [Field F] in
/-- Every distinct raw row of a source is valid. -/
theorem publicGeneralRawRowProgram_valid
    (L : WeightedLanguage F d)
    (source : PublicGeneralInstanceInput L) :
    ∀ row ∈ publicDistinctRawRowProgram.run source.val,
      PublicGeneralRawRowValid L row := by
  rw [publicDistinctRawRowProgram_run]
  intro row hrow
  obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨hpositive, hwell⟩ := source.property
  have hwidth : source.val.variableCount - 1 + 1 =
      source.val.variableCount := by omega
  have hitemWell := hwell.constraintWellFormed item hitem
  exact ⟨by simpa only [hwidth] using hitemWell.variables_lt,
    by simpa only [hwidth] using hitemWell⟩

def PublicGeneralRawRowValid.toRoute
    {L : WeightedLanguage F d}
    (row : {row : RawConstraint × ℕ //
      PublicGeneralRawRowValid L row}) :
    PublicScopeRouteInput :=
  ⟨row.val, row.property.1⟩

/-- Reinterpret one certified row as a route input without changing
any input bits. -/
noncomputable def publicGeneralRawRowToRouteProgram
    (L : WeightedLanguage F d) :
    Program
      {row : RawConstraint × ℕ // PublicGeneralRawRowValid L row}
      PublicScopeRouteInput
      (BitEncoding.restrict rawRowEncoding
        (PublicGeneralRawRowValid L))
      publicScopeRouteInputBitEncoding where
  run row := PublicGeneralRawRowValid.toRoute row
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicGeneralRawRowValid L row} => row.val)
      (function := fun row =>
        PublicGeneralRawRowValid.toRoute row)
      (raw := (Program.identity rawRowEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicGeneralRawRowValid L row} => row.val)
      (function := fun row =>
        PublicGeneralRawRowValid.toRoute row)
      (raw := (Program.identity rawRowEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The canonical route inputs of a public general instance. -/
noncomputable def publicGeneralInstanceCanonicalInputs
    (L : WeightedLanguage F d)
    (source : PublicGeneralInstanceInput L) :
    List PublicScopeRouteInput :=
  (listSubtypeOfForall (PublicGeneralRawRowValid L)
    (publicDistinctRawRowProgram.run source.val)
    (publicGeneralRawRowProgram_valid L source)).map
      PublicGeneralRawRowValid.toRoute

/-- Literal constraint order, with one proof-erased route input per
row, from only the original public instance word. -/
noncomputable def publicGeneralInstanceCanonicalInputsProgram
    (L : WeightedLanguage F d) :
    Program (PublicGeneralInstanceInput L)
      (List PublicScopeRouteInput)
      (publicGeneralInstanceInputBitEncoding L)
      (listBitEncoding publicScopeRouteInputBitEncoding) := by
  let I := rawRowEncoding
  let P := PublicGeneralRawRowValid L
  let raw := publicDistinctRawRowProgram.restrictInput
    (predicate := PublicGeneralInstanceValid L)
  let certified := raw.certifyOutput
    (predicate := fun rows : List (RawConstraint × ℕ) =>
      ∀ row ∈ rows, P row)
    (publicGeneralRawRowProgram_valid L)
  let pointwise := (proofErasedForallListProgram P I).comp
    certified
  exact (mapFramedList
    (publicGeneralRawRowToRouteProgram L)).comp pointwise

omit [Field F] in
/-- `publicGeneralInstanceCanonicalInputsProgram` computes `publicGeneralInstanceCanonicalInputs`. -/
@[simp] theorem publicGeneralInstanceCanonicalInputsProgram_run
    (L : WeightedLanguage F d)
    (source : PublicGeneralInstanceInput L) :
    (publicGeneralInstanceCanonicalInputsProgram L).run source =
      publicGeneralInstanceCanonicalInputs L source := rfl

/-- Costed exact correction row for every literal constraint,
including repeated scopes and identically zero signature tables. -/
noncomputable def publicGeneralInstanceScalarRowProgram
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ) :
    Program (PublicGeneralInstanceInput L) (List P.K)
      (publicGeneralInstanceInputBitEncoding L)
      (listBitEncoding P.bitEncoding) :=
  (mapFramedList
    (publicPlacedConstraintScalarProgram P
      routeUnit curlUnit)).comp
    (publicGeneralInstanceCanonicalInputsProgram L)

/-- The scalar row program lists the scalars of the constraints of a general instance. -/
@[simp] theorem publicGeneralInstanceScalarRowProgram_run
    (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (routeUnit curlUnit : P.Kˣ)
    (source : PublicGeneralInstanceInput L) :
    (publicGeneralInstanceScalarRowProgram P L
      routeUnit curlUnit).run source =
      (publicGeneralInstanceCanonicalInputs L source).map
        (publicPlacedConstraintScalarProgram P
          routeUnit curlUnit).run := by
  simp [publicGeneralInstanceScalarRowProgram]

end SymPlGH.Bridge
