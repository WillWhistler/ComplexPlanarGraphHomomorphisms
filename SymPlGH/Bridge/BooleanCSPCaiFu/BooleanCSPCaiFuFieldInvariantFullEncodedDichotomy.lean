module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityEasyClassBridge
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricUnaryEncodedHardInterface
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuChartParityAffine
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsTwoSymbolObstruction
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIsingSymbolClassObstruction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFieldInvariantEasyClass

/-!
# Public Cai–Fu classification with the realizing affine field

The encoded classification with an affine witness in the input
presentation field is `caiFuFullEncodedDichotomy`. Here the affine member
uses the algebraic closure, so the public A/P/chart statement does not
require the input field to contain a square root of minus one. The
hard direction for every fixed language is explicitly a premise.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

/-- Cai–Fu Definition 2.10 with its literal `Complex.I`, for
algebraic input tables, alongside product and checked H₂M charts. -/
def FixedLanguageCaiFuLiteralComplexCheckedEasyClass
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  FixedLanguageProductType P language ∨
    Nonempty (FixedLanguageCaiFuComplexAffineData P language) ∨
    FixedLanguageCaiFuH2MChartClass P language

/-- Every literal complex affine witness belongs to the public
field-invariant class; product and chart membership are unchanged. -/
theorem fixedLanguageCaiFuLiteralComplex_to_fieldInvariant
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (h : FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language) :
    FixedLanguageCaiFuFieldInvariantCheckedEasyClass P language := by
  rcases h with hproduct | hcomplex | hchart
  · exact Or.inl hproduct
  · obtain ⟨data⟩ := hcomplex
    exact fixedLanguageCaiFuComplexAffine_to_fieldInvariant P language data
  · exact Or.inr (Or.inr hchart)

/-- The literal complex class has the checked original-field evaluator
on the complete incidence bytes. -/
theorem fixedLanguageCaiFuLiteralComplex_inFP
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (h : FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) :=
  fixedLanguageCaiFuFieldInvariantCheckedEasyClass_inFP
    P language (fixedLanguageCaiFuLiteralComplex_to_fieldInvariant
      P language h)

/-- The literal Definition 2.10 classification's exact missing hard
statement. It is deliberately separate from the narrower old
same-field predicate. -/
def CaiFuLiteralComplexFullEncodedHardDirection
    (P : Presentation 2) : Prop :=
  ∀ language : WeightedLanguage P.K 2,
    ¬ FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language →
      FixedLanguageRawPlanarIncidenceCSPTuringHard P language

/-- Exact encoded alternatives with Definition 2.10 written in ℂ. -/
def CaiFuLiteralComplexEncodedAlternatives
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  (FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language ∧
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language)) ∨
  (¬ FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language ∧
    FixedLanguageRawPlanarIncidenceCSPTuringHard P language)

/-- Given the hardness direction, every language over the presentation satisfies the literal
    complex encoded alternatives. -/
theorem cai_fu_literal_complex_full_encoded_dichotomy
    (P : Presentation 2)
    (hHard : CaiFuLiteralComplexFullEncodedHardDirection P)
    (language : WeightedLanguage P.K 2) :
    CaiFuLiteralComplexEncodedAlternatives P language := by
  by_cases hclass : FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language
  · exact Or.inl ⟨hclass,
      fixedLanguageCaiFuLiteralComplex_inFP P language hclass⟩
  · exact Or.inr ⟨hclass, hHard language hclass⟩

/-- Literal Cai–Fu A/P/`\widehat M`, with the graph-matchgate
predicate supplied by its ordered planar graph semantics. -/
def CaiFuLiteralComplexGraphEasyClass
    (P : Presentation 2)
    (graphMatchgate : WeightedLanguage P.K 2 → Prop)
    (language : WeightedLanguage P.K 2) : Prop :=
  FixedLanguageProductType P language ∨
    Nonempty (FixedLanguageCaiFuComplexAffineData P language) ∨
    graphMatchgate language

/-- The literal complex easy class agrees with its checked form. -/
theorem caiFuLiteralComplexGraphEasyClass_iff_checked
    (P : Presentation 2)
    (graphMatchgate : WeightedLanguage P.K 2 → Prop)
    (hChart : ∀ language,
      graphMatchgate language ↔
        FixedLanguageCaiFuH2MChartClass P language)
    (language : WeightedLanguage P.K 2) :
    CaiFuLiteralComplexGraphEasyClass P graphMatchgate language ↔
      FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language := by
  unfold CaiFuLiteralComplexGraphEasyClass
    FixedLanguageCaiFuLiteralComplexCheckedEasyClass
  simp only [hChart language]

/-- The paper-facing graph-matchgate reading needs exactly two
source results: the all-language hard direction and the ordered
graph-to-chart equivalence. Neither is inferred here. -/
theorem caiFuLiteralComplexGraphEncodedDichotomy
    (P : Presentation 2)
    (graphMatchgate : WeightedLanguage P.K 2 → Prop)
    (hChart : ∀ language,
      graphMatchgate language ↔
        FixedLanguageCaiFuH2MChartClass P language)
    (hHard : CaiFuLiteralComplexFullEncodedHardDirection P)
    (language : WeightedLanguage P.K 2) :
    (CaiFuLiteralComplexGraphEasyClass P graphMatchgate language ∧
      InFP
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
        (valueBitEncoding P)
        (fixedLanguageRawPlanarIncidenceCSPValue P language)) ∨
    (¬ CaiFuLiteralComplexGraphEasyClass P graphMatchgate language ∧
      FixedLanguageRawPlanarIncidenceCSPTuringHard P language) := by
  have hiff := caiFuLiteralComplexGraphEasyClass_iff_checked
    P graphMatchgate hChart language
  rcases cai_fu_literal_complex_full_encoded_dichotomy P hHard language with
    ⟨hclass, hfp⟩ | ⟨hnot, hhard⟩
  · exact Or.inl ⟨hiff.mpr hclass, hfp⟩
  · exact Or.inr ⟨fun h => hnot (hiff.mp h), hhard⟩

end SymPlGH.Bridge
