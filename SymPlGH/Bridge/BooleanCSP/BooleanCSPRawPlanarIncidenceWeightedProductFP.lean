module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPProductTypeWeightedCorrect
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceFiniteFrameFP
public import SymPlGH.Bridge.Challenge.ChallengeValueMachine

/-!
# Full product-type evaluation on encoded planar-incidence CSPs

For one fixed Boolean weighted language, every local signature may be
a scalar times arbitrary unary factors and equality/disequality
factors on ordered port pairs. The local factorization is chosen once
for that language. A standard-TM2 program computes the exact weighted
CSP value on the fully encoded planar-incidence source, using the
fixed presentation's public value encoding. Zero weights, repeated
ports, isolates, and nullary constraints are included.

This gives the algorithmic side for Cai–Fu's product-type class on
this explicit source representation. It does not assert Cai–Fu's
hardness theorem or synthesize a planar embedding from a bare CSP.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- A single source-paid exact evaluator for a fixed product-type
factorization. The complete incidence map is charged as input even
though its geometry is not used by the arithmetic backend. -/
noncomputable def fixedLanguageRawPlanarIncidenceWeightedProductProgram
    (data : FixedLanguageProductTypeData P language) :
    Program (FixedLanguageRawPlanarIncidenceSource P language) P.K
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) :=
  ((presentation_value_encoding_adapters P).toStatementProgram).comp
    ((fixedProductTypeWeightedProgram P language data).comp
      (fixedLanguageRawPlanarIncidenceCodeProgram P language))

/-- Exact denoted value on every certified encoded planar-incidence
source of the fixed weighted language. -/
theorem fixedLanguageRawPlanarIncidenceWeightedProductProgram_exact
    (data : FixedLanguageProductTypeData P language)
    (input : FixedLanguageRawPlanarIncidenceSource P language) :
    (fixedLanguageRawPlanarIncidenceWeightedProductProgram
      P language data).run input =
      fixedLanguageRawPlanarIncidenceCSPValue P language input := by
  change (fixedProductTypeWeightedProgram
      P language data).run input.val.1 =
      (input.val.1.denoteWeighted language
        input.property.wellFormed).partitionFunction
  exact fixedProductTypeWeightedProgram_checked
    P language data input.val.1 input.property.wellFormed

end SymPlGH.Bridge
