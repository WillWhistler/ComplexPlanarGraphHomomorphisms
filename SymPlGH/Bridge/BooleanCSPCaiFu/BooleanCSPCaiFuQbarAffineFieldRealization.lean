module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineFieldExtensionFP
public import SymPlGH.Statement.FiniteQbarPresentationExtension

/-!
# Finite exact realization of Qbar-valued Cai–Fu affine data

An affine witness for the embedded original language uses one fourth
root and finitely many symbol scalars in `Qbar`. Adjoining those
constants to the original exact presentation gives one fixed number
field. Its embedded signature tables are exactly the original ones,
and the witness descends to this finite field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open scoped Classical

variable (P : Presentation 2)
  (language : WeightedLanguage P.K 2)

/-- A Definition 2.10 affine witness in `Qbar` for the original
language's embedded tables. There is no finite-dimensional
presentation of all of `Qbar`; the finite coefficients below are
adjoined to a finite presentation. -/
structure FixedLanguageCaiFuQbarAffineData (ι : Qbar) where
  supportRows : (label : Fin language.signatureCount) → List BoolParityRow
  supportWidth : ∀ label, ∀ row ∈ supportRows label,
    row.1.length = language.arity label
  scalar : Fin language.signatureCount → Qbar
  phaseTerms : (label : Fin language.signatureCount) →
    List (AffineParityCoefficientTerm (language.arity label))
  exact : ∀ label assignment,
    P.intoQbar (language.signature label assignment) =
      if ∀ row ∈ supportRows label,
          BoolParityRow.Satisfied row
            (List.ofFn fun port => decide (assignment port = 1))
      then scalar label * fourthPhase ι
        (affineCoefficientRawExponent (phaseTerms label)
          (fun port => if assignment port = 1 then 1 else 0))
      else 0

/-- The finite constants needed beyond the original field are one
fourth root and the fixed scalar belonging to each language symbol. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.constants
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι) :
    Finset Qbar :=
  insert ι (Finset.univ.image data.scalar)

/-- The finite presentation realizing the affine data. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.presentation
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι) :
    Presentation 2 :=
  P.extendFiniteQbarConstants data.constants
    (P.palette.map (P.intoExtendedQbarField data.constants).toRingHom)

/-- The embedding of the original coefficient field into the realizing field. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.embedding
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι) :
    P.K →ₐ[ℚ] data.presentation.K :=
  P.intoExtendedQbarField data.constants

/-- The root `ι` as an element of the realizing field. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.root
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι) :
    data.presentation.K :=
  ⟨ι, P.constant_mem_extendedQbarField data.constants ι
    (Finset.mem_insert_self _ _)⟩

/-- The chosen root of the affine data squares to `-1`. -/
theorem FixedLanguageCaiFuQbarAffineData.root_sq
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι)
    (hι : ι ^ 2 = -1) :
    data.root ^ 2 = -1 := by
  apply Subtype.ext
  exact hι

/-- All fixed Qbar scalar coefficients belong to the chosen finite
extension. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.scalarInExtension
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι)
    (label : Fin language.signatureCount) : data.presentation.K :=
  ⟨data.scalar label,
    P.constant_mem_extendedQbarField data.constants (data.scalar label)
      (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨label, Finset.mem_univ _, rfl⟩))⟩

/-- Restrict the Qbar witness to the finite presentation. The exact
table equation is reflected by the subtype embedding into `Qbar`. -/
noncomputable def FixedLanguageCaiFuQbarAffineData.toFiniteAffineData
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι) :
    FixedLanguageCaiFuAffineData data.presentation
      (language.mapValues data.embedding) data.root where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar := data.scalarInExtension
  phaseTerms := data.phaseTerms
  exact := by
    intro label assignment
    apply Subtype.ext
    have hleft :
        ((language.mapValues data.embedding).signature label assignment).val =
          P.intoQbar (language.signature label assignment) := rfl
    rw [hleft, data.exact label assignment]
    split_ifs with hfirst hsecond
    · rfl
    · exact (hsecond (by intro row hrow; exact hfirst row hrow)).elim
    · rename_i hsecond
      exact (hfirst (by intro row hrow; exact hsecond row hrow)).elim
    · rfl

/-- Every Qbar affine witness is realized over one fixed finite
extension of the original exact field. -/
theorem FixedLanguageCaiFuQbarAffineData.over_extension
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι)
    (hι : ι ^ 2 = -1) :
    FixedLanguageCaiFuAffineOverExtension P language := by
  exact ⟨data.presentation, data.embedding, data.root,
    FixedLanguageCaiFuQbarAffineData.root_sq P language data hι,
    ⟨data.toFiniteAffineData⟩⟩

/-- Official full-planar-incidence FP result when the published affine
witness is supplied in Qbar rather than in the original coefficient
presentation. -/
theorem fixedLanguageCaiFuQbarAffine_inFP
    {ι : Qbar} (data : FixedLanguageCaiFuQbarAffineData P language ι)
    (hι : ι ^ 2 = -1) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) :=
  fixedLanguageCaiFuAffineOverExtension_inFP P language
    (FixedLanguageCaiFuQbarAffineData.over_extension P language data hι)

end SymPlGH.Bridge
