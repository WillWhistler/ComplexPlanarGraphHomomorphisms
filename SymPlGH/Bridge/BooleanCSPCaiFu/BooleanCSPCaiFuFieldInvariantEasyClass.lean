module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuComplexAffineWitness
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityEasyClassBridge

/-!
# The field-independent affine member of Cai–Fu's easy class

An affine witness may use coefficients in the algebraic closure even
when the weighted input language is presented over a smaller exact
field. The product and checked H₂M chart alternatives retain their
exact semantics. The affine alternative here is the literal
Qbar denotation of Definition 2.10, obtained also from a complex
witness with `Complex.I`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Complexity

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Map a same-field affine witness to the algebraic closure without
altering support or phase rows. -/
noncomputable def FixedLanguageCaiFuAffineData.toQbarAffineData
    {ι : P.K} (data : FixedLanguageCaiFuAffineData P language ι) :
    FixedLanguageCaiFuQbarAffineData P language (P.intoQbar ι) where
  supportRows := data.supportRows
  supportWidth := data.supportWidth
  scalar label := P.intoQbar (data.scalar label)
  phaseTerms := data.phaseTerms
  exact := by
    intro label assignment
    rw [data.exact]
    split_ifs <;> simp [fourthPhase]

/-- The published A/P/H₂M easy class, with Definition 2.10 allowed
to use its realizing algebraic field. The fixed input/output exact
presentation is not enlarged at the public boundary. -/
def FixedLanguageCaiFuFieldInvariantCheckedEasyClass : Prop :=
  FixedLanguageProductType P language ∨
    (∃ ι : Qbar, ι ^ 2 = -1 ∧
      Nonempty (FixedLanguageCaiFuQbarAffineData P language ι)) ∨
    FixedLanguageCaiFuH2MChartClass P language

/-- A literal complex Definition 2.10 witness for algebraic input
tables belongs to the field-independent easy class. -/
theorem fixedLanguageCaiFuComplexAffine_to_fieldInvariant
    (data : FixedLanguageCaiFuComplexAffineData P language) :
    FixedLanguageCaiFuFieldInvariantCheckedEasyClass P language :=
  Or.inr (Or.inl ⟨caiFuQbarImaginary, caiFuQbarImaginary_sq,
    ⟨data.toQbarAffineData P language⟩⟩)

/-- Every branch has a paid standard-TM2 evaluator on the
complete planar incidence input and original-field output. -/
theorem fixedLanguageCaiFuFieldInvariantCheckedEasyClass_inFP
    (hclass : FixedLanguageCaiFuFieldInvariantCheckedEasyClass
      P language) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  rcases hclass with hproduct | ⟨ι, hι, ⟨data⟩⟩ | hchart
  · exact (FixedLanguageCheckedAlgorithm.ofProductType P language
      (FixedLanguageProductTypeData.ofMember P language hproduct)).inFP
        P language
  · exact fixedLanguageCaiFuQbarAffine_inFP P language data hι
  · exact fixedLanguageCaiFuH2MChartClass_inFP P language hchart

end SymPlGH.Bridge
