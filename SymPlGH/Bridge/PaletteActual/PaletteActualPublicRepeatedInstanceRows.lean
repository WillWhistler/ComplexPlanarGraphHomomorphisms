module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedPlacedProgram
public import SymPlGH.Complexity.Structured.FramedListProofErasedForall
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Whole public CSP instance as repeated-scope inputs

A positive global-width CSP instance prints one constraint-and-unary-
width row per literal occurrence. Only language well-formedness is
required; variable IDs may repeat within each scope. The row validity
proofs are erased, so the source remains the original public CSP word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

abbrev rawRepeatedRowEncoding :=
  prodBitEncoding RawConstraint.bitEncoding unaryNatBitEncoding

/-- All constraints are valid for the fixed weighted language, with
at least one global variable on the unary public cable. -/
def PublicRepeatedInstanceValid
    (L : WeightedLanguage F d) (code : RawInstance) : Prop :=
  0 < code.variableCount ∧
  code.WellFormed L.toIndexedArityFamily

/-- Public CSP instances valid for the language, scopes possibly repeated. -/
abbrev PublicRepeatedInstanceInput
    (L : WeightedLanguage F d) :=
  { code : RawInstance // PublicRepeatedInstanceValid L code }

/-- The bit encoding of `PublicRepeatedInstanceInput L`. -/
noncomputable def publicRepeatedInstanceInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicRepeatedInstanceInput L) :=
  BitEncoding.restrict RawInstance.complexityBitEncoding _

/-- Pointwise validity of a source-paid public constraint row. -/
def PublicRepeatedRawRowValid
    (L : WeightedLanguage F d)
    (row : RawConstraint × ℕ) : Prop :=
  (∀ value ∈ row.1.scope, value < row.2 + 1) ∧
  row.1.WellFormed L.toIndexedArityFamily (row.2 + 1)

omit [Field F] in
/-- Every raw row of a repeated source is valid. -/
theorem publicRepeatedRawRowProgram_valid
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    ∀ row ∈ publicDistinctRawRowProgram.run source.val,
      PublicRepeatedRawRowValid L row := by
  rw [publicDistinctRawRowProgram_run]
  intro row hrow
  obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨hpositive, hwell⟩ := source.property
  have hwidth : source.val.variableCount - 1 + 1 =
      source.val.variableCount := by omega
  have hitemWell := hwell.constraintWellFormed item hitem
  exact ⟨by simpa only [hwidth] using hitemWell.variables_lt,
    by simpa only [hwidth] using hitemWell⟩

def PublicRepeatedRawRowValid.toNested
    {L : WeightedLanguage F d}
    (row : {row : RawConstraint × ℕ //
      PublicRepeatedRawRowValid L row}) :
    PublicRepeatedScopeInput L :=
  ⟨⟨row.val, row.property.1⟩, row.property.2⟩

/-- Retype a proof-erased raw row to the nested public repeated-scope
source shape without changing a single encoded bit. -/
noncomputable def publicRepeatedRawRowToNestedProgram
    (L : WeightedLanguage F d) :
    Program
      {row : RawConstraint × ℕ // PublicRepeatedRawRowValid L row}
      (PublicRepeatedScopeInput L)
      (BitEncoding.restrict rawRepeatedRowEncoding
        (PublicRepeatedRawRowValid L))
      (publicRepeatedScopeInputBitEncoding L) where
  run row := PublicRepeatedRawRowValid.toNested row
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicRepeatedRawRowValid L row} => row.val)
      (function := fun row =>
        PublicRepeatedRawRowValid.toNested row)
      (raw := (Program.identity rawRepeatedRowEncoding).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun row :
        {row : RawConstraint × ℕ //
          PublicRepeatedRawRowValid L row} => row.val)
      (function := fun row =>
        PublicRepeatedRawRowValid.toNested row)
      (raw := (Program.identity rawRepeatedRowEncoding).polytime)
    · intro _; rfl
    · intro _; rfl

/-- The source's constraints, in their original order, with only
erased row-validity certificates added. -/
noncomputable def publicRepeatedInstanceCanonicalInputs
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    List (PublicRepeatedScopeInput L) :=
  (listSubtypeOfForall (PublicRepeatedRawRowValid L)
    (publicDistinctRawRowProgram.run source.val)
    (publicRepeatedRawRowProgram_valid L source)).map
      PublicRepeatedRawRowValid.toNested

/-- Costed printing of all public repeated-scope rows from the
original CSP instance word. -/
noncomputable def publicRepeatedInstanceCanonicalInputsProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedInstanceInput L)
      (List (PublicRepeatedScopeInput L))
      (publicRepeatedInstanceInputBitEncoding L)
      (listBitEncoding (publicRepeatedScopeInputBitEncoding L)) := by
  let I := rawRepeatedRowEncoding
  let P := PublicRepeatedRawRowValid L
  let raw := publicDistinctRawRowProgram.restrictInput
    (predicate := PublicRepeatedInstanceValid L)
  let certified := raw.certifyOutput
    (predicate := fun rows : List (RawConstraint × ℕ) =>
      ∀ row ∈ rows, P row)
    (publicRepeatedRawRowProgram_valid L)
  let pointwise := (proofErasedForallListProgram P I).comp
    certified
  exact (mapFramedList
    (publicRepeatedRawRowToNestedProgram L)).comp pointwise

omit [Field F] in
/-- The canonical inputs program lists the canonical inputs of a repeated instance. -/
@[simp] theorem publicRepeatedInstanceCanonicalInputsProgram_run
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    (publicRepeatedInstanceCanonicalInputsProgram L).run source =
      publicRepeatedInstanceCanonicalInputs L source := rfl

omit [Field F] in
/-- Forgetting the erased row certificates returns the original
constraint list in exactly the original order. -/
theorem publicRepeatedInstanceCanonicalInputs_items
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    (publicRepeatedInstanceCanonicalInputs L source).map
      (fun input => input.val.val.1) = source.val.constraints := by
  unfold publicRepeatedInstanceCanonicalInputs
  simp only [List.map_map]
  have hcert := listSubtypeOfForall_map_val
    (PublicRepeatedRawRowValid L)
    (publicDistinctRawRowProgram.run source.val)
    (publicRepeatedRawRowProgram_valid L source)
  have hmap := congrArg (List.map Prod.fst) hcert
  simp only [List.map_map] at hmap
  calc
    _ = (listSubtypeOfForall (PublicRepeatedRawRowValid L)
          (publicDistinctRawRowProgram.run source.val)
          (publicRepeatedRawRowProgram_valid L source)).map
            (Prod.fst ∘ Subtype.val) := rfl
    _ = (publicDistinctRawRowProgram.run source.val).map Prod.fst :=
      hmap
    _ = source.val.constraints := by
      rw [publicDistinctRawRowProgram_run]
      simp [Function.comp_def]

omit [Field F] in
/-- Every public repeated-scope row retains the single declared
global cable width. -/
theorem publicRepeatedInstanceCanonicalInputs_widths
    (L : WeightedLanguage F d)
    (source : PublicRepeatedInstanceInput L) :
    (publicRepeatedInstanceCanonicalInputs L source).map
      (fun input => input.val.val.2 + 1) =
        List.replicate source.val.constraints.length
          source.val.variableCount := by
  unfold publicRepeatedInstanceCanonicalInputs
  simp only [List.map_map]
  have hcert := listSubtypeOfForall_map_val
    (PublicRepeatedRawRowValid L)
    (publicDistinctRawRowProgram.run source.val)
    (publicRepeatedRawRowProgram_valid L source)
  have hmap := congrArg (List.map (fun pair => pair.2 + 1)) hcert
  simp only [List.map_map] at hmap
  have hwidth : source.val.variableCount - 1 + 1 =
      source.val.variableCount := by
    have hpositive := source.property.1
    omega
  calc
    _ = (listSubtypeOfForall (PublicRepeatedRawRowValid L)
          (publicDistinctRawRowProgram.run source.val)
          (publicRepeatedRawRowProgram_valid L source)).map
            ((fun pair => pair.2 + 1) ∘ Subtype.val) := rfl
    _ = (publicDistinctRawRowProgram.run source.val).map
          (fun pair => pair.2 + 1) := hmap
    _ = List.replicate source.val.constraints.length
          source.val.variableCount := by
      rw [publicDistinctRawRowProgram_run]
      simp [Function.comp_def, hwidth]

end SymPlGH.Bridge
