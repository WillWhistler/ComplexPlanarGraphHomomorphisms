module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCanonicalH2MFP

/-!
# Semantic H₂M bordered-chart class for a fixed Boolean language

Membership means that every ordered semantic symbol has a bordered
matchgate chart after the same inverse-Hadamard right transform. The
canonical palette supplies the fixed copy, equality, and marker
charts, so this per-symbol proposition suffices for the source-facing
exact evaluator. Graph-matchgate realizability is a separate class
equivalence obligation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Core.Gaussian

/-- Every semantic symbol has a chart in the common Cai–Fu Hadamard
basis, with its original ordered ports. -/
def FixedLanguageCaiFuH2MChartClass
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  ∀ label : Fin language.signatureCount,
    Nonempty (OrdinaryBorderedMatchgateChart
      (SymPlGH.Problem.Holographic.presentation
        (caiFuCanonicalH2MPresentation P language)
        (caiFuHadamardMatrix (F := P.K)))
      (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := P.K))
        (fixedLanguageSymbolSignature P language label)))

/-- The per-symbol semantic class has an exact standard-TM2
evaluator on the original fully encoded fixed-language CSP source. -/
theorem fixedLanguageCaiFuH2MChartClass_inFP
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (hclass : FixedLanguageCaiFuH2MChartClass P language) :
    InFP
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  classical
  exact caiFuCanonicalH2MSource_inFP P language
    (fun label => Classical.choice (hclass label))

end SymPlGH.Bridge
