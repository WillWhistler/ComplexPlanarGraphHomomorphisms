module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPolynomialAffineParityConversion
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineInFP
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass

/-!
# Equivalent affine descriptions in the checked Cai–Fu easy class

Definitions 2.9 and 2.10 give two exact descriptions of the same
affine signature tables. The conversions are uniform in every label
of one fixed language. This module uses them to exchange the class
witnesses and selects the product, affine, or H₂M
evaluator on the complete encoded planar incidence source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Core.Gaussian

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- The checked semantic easy class with its affine member written
as a list of parity forms, as in Cai–Fu Definition 2.10. -/
def FixedLanguageCaiFuParityCheckedEasyClass : Prop :=
  FixedLanguageProductType P language ∨
    (∃ ι : P.K, ι ^ 2 = -1 ∧
      Nonempty (FixedLanguageCaiFuAffineData P language ι)) ∨
    FixedLanguageCaiFuH2MChartClass P language

/-- A Definition 2.10 affine witness supplies the common checked
algorithm structure, with exact value on every certified source. -/
noncomputable def FixedLanguageCheckedAlgorithm.ofCaiFuAffineParity
    {ι : P.K} (data : FixedLanguageCaiFuAffineData P language ι)
    (hι : ι ^ 2 = -1) :
    FixedLanguageCheckedAlgorithm P language where
  program := fixedLanguageCaiFuAffineProgram P language data hι
  exact := fixedLanguageCaiFuAffineProgram_exact P language data hι

/-- Select one standard-TM2 evaluator from the fixed
language's checked product, parity-affine, or H₂M witness. -/
noncomputable def FixedLanguageCaiFuParityCheckedEasyClass.algorithm
    (hclass : FixedLanguageCaiFuParityCheckedEasyClass P language) :
    FixedLanguageCheckedAlgorithm P language := by
  classical
  refine Classical.choice ?_
  rcases hclass with hproduct | haffine | hmatchgate
  · exact ⟨FixedLanguageCheckedAlgorithm.ofProductType P language
      (FixedLanguageProductTypeData.ofMember P language hproduct)⟩
  · obtain ⟨ι, hι, ⟨data⟩⟩ := haffine
    exact ⟨FixedLanguageCheckedAlgorithm.ofCaiFuAffineParity
      P language data hι⟩
  · let charts := fun label => Classical.choice (hmatchgate label)
    exact ⟨{
      program := caiFuCanonicalH2MSourceProgram P language charts
      exact := caiFuCanonicalH2MSourceProgram_exact P language charts
    }⟩

end SymPlGH.Bridge
