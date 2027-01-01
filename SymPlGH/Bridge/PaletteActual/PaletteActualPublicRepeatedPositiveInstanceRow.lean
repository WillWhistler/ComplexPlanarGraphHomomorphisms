module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceRows

/-!
# Whole public positive-scope CSP factor row

For a well-formed public CSP instance whose constraints each have at
least one distinct variable, the canonical repeated-scope rows are
proof-erased positive inputs. Mapping the costed physical placement
writer emits one actual global-width factor per literal occurrence.
Nullary constraints have the separate zero-width compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- An instance whose raw constraints have nonempty first-occurrence
scopes. This adds no runtime bytes to the ordinary CSP word. -/
abbrev PublicRepeatedPositiveInstanceInput
    (L : WeightedLanguage F d) :=
  { source : PublicRepeatedInstanceInput L //
    ∀ item ∈ source.val.constraints, 0 < item.firstScope.length }

/-- The bit encoding of `PublicRepeatedPositiveInstanceInput L`. -/
noncomputable def publicRepeatedPositiveInstanceInputBitEncoding
    (L : WeightedLanguage F d) :
    BitEncoding (PublicRepeatedPositiveInstanceInput L) :=
  BitEncoding.restrict (publicRepeatedInstanceInputBitEncoding L) _

omit [Field F] in
/-- Every printed canonical row has positive first-scope width by the
source predicate and retains the same literal raw constraint. -/
theorem publicRepeatedPositiveInstanceCanonicalInputs_valid
    (L : WeightedLanguage F d)
    (source : PublicRepeatedPositiveInstanceInput L) :
    ∀ row ∈ publicRepeatedInstanceCanonicalInputs L source.val,
      0 < row.val.val.1.firstScope.length := by
  intro row hrow
  have hitems := publicRepeatedInstanceCanonicalInputs_items
    L source.val
  have hmem : row.val.val.1 ∈ source.val.val.constraints := by
    rw [← hitems]
    exact List.mem_map.mpr ⟨row, hrow, rfl⟩
  exact source.property _ hmem

/-- The proof-erased positive rows are the literal canonical rows with
one extra erased positivity certificate each. -/
noncomputable def publicRepeatedPositiveInstanceCanonicalInputs
    (L : WeightedLanguage F d)
    (source : PublicRepeatedPositiveInstanceInput L) :
    List (PublicRepeatedPositiveInput L) :=
  listSubtypeOfForall
    (fun row : PublicRepeatedScopeInput L =>
      0 < row.val.val.1.firstScope.length)
    (publicRepeatedInstanceCanonicalInputs L source.val)
    (publicRepeatedPositiveInstanceCanonicalInputs_valid L source)

/-- Source-paid, proof-erased conversion of all public repeated rows
to the positive-width branch input. -/
noncomputable def publicRepeatedPositiveInstanceCanonicalInputsProgram
    (L : WeightedLanguage F d) :
    Program (PublicRepeatedPositiveInstanceInput L)
      (List (PublicRepeatedPositiveInput L))
      (publicRepeatedPositiveInstanceInputBitEncoding L)
      (listBitEncoding (publicRepeatedPositiveInputBitEncoding L)) := by
  let R := publicRepeatedScopeInputBitEncoding L
  let raw : Program (PublicRepeatedPositiveInstanceInput L)
      (List (PublicRepeatedScopeInput L))
      (publicRepeatedPositiveInstanceInputBitEncoding L)
      (listBitEncoding R) :=
    (publicRepeatedInstanceCanonicalInputsProgram L).comp
    (Program.eraseSubtype
      (publicRepeatedInstanceInputBitEncoding L)
      (fun source : PublicRepeatedInstanceInput L =>
        ∀ item ∈ source.val.constraints,
          0 < item.firstScope.length))
  let predicate : PublicRepeatedScopeInput L → Prop :=
    fun row => 0 < row.val.val.1.firstScope.length
  let certified := raw.certifyOutput
    (predicate := fun rows : List (PublicRepeatedScopeInput L) =>
      ∀ row ∈ rows, predicate row)
    (publicRepeatedPositiveInstanceCanonicalInputs_valid L)
  exact (proofErasedForallListProgram predicate R).comp certified

omit [Field F] in
/-- `publicRepeatedPositiveInstanceCanonicalInputsProgram` computes `publicRepeatedPositiveInstanceCanonicalInputs`. -/
@[simp] theorem publicRepeatedPositiveInstanceCanonicalInputsProgram_run
    (L : WeightedLanguage F d)
    (source : PublicRepeatedPositiveInstanceInput L) :
    (publicRepeatedPositiveInstanceCanonicalInputsProgram L).run
        source =
      publicRepeatedPositiveInstanceCanonicalInputs L source := rfl

end SymPlGH.Bridge
