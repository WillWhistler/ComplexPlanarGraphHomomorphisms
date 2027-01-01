module

public import SymPlGH.Problem.BooleanCSPProductTypeComponentFrame
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Statement.Defs

/-!
# Fixed-language product-type CSP value

One fixed table of unary and binary parity factors per language label
gives the same factorization at every occurrence of that label in a
numeric CSP source. The data are chosen once for the language; no
source-specific factorization is smuggled into an algorithm.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped BigOperators Classical
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable (P : Presentation 2) (language : WeightedLanguage P.K 2)

/-- Concrete product-type factors for every fixed language label. -/
structure FixedLanguageProductTypeData where
  scalar : Fin language.signatureCount → P.K
  unary : (label : Fin language.signatureCount) →
    Fin (language.arity label) → Fin 2 → P.K
  relations : (label : Fin language.signatureCount) →
    List (BooleanPortParity (language.arity label))
  signature_eq : ∀ (label : Fin language.signatureCount)
      (assignment : Fin (language.arity label) → Fin 2),
    language.signature label assignment =
      scalar label *
        (∏ port, unary label port (assignment port)) *
        (if ∀ relation ∈ relations label,
            relation.Holds assignment then 1 else 0)

/-- Membership of each fixed table in Cai–Fu's product-type class,
expressed with ordered local ports. -/
def FixedLanguageProductType : Prop :=
  ∀ label : Fin language.signatureCount,
    ∃ (scalar : P.K)
      (unary : Fin (language.arity label) → Fin 2 → P.K)
      (relations : List (BooleanPortParity (language.arity label))),
      ∀ assignment : Fin (language.arity label) → Fin 2,
        language.signature label assignment =
          scalar * (∏ port, unary port (assignment port)) *
            (if ∀ relation ∈ relations,
                relation.Holds assignment then 1 else 0)

/-- A fixed finite language permits one global choice of its local
product representation. The choice is independent of the input code. -/
noncomputable def FixedLanguageProductTypeData.ofMember
    (hmember : FixedLanguageProductType P language) :
    FixedLanguageProductTypeData P language where
  scalar label := Classical.choose (hmember label)
  unary label := Classical.choose (Classical.choose_spec (hmember label))
  relations label := Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec (hmember label)))
  signature_eq label assignment :=
    Classical.choose_spec
      (Classical.choose_spec
        (Classical.choose_spec (hmember label))) assignment

/-- Product-type data for a language witnesses that the language is of product type. -/
theorem FixedLanguageProductTypeData.member
    (data : FixedLanguageProductTypeData P language) :
    FixedLanguageProductType P language := by
  intro label
  exact ⟨data.scalar label, data.unary label,
    data.relations label, data.signature_eq label⟩

/-- Pull the fixed factor tables back along every checked source
constraint label. Repeated variables remain distinct local ports. -/
noncomputable def FixedLanguageProductTypeData.instanceFactorization
    (data : FixedLanguageProductTypeData P language)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily) :
    ProductTypeFactorization (code.denoteWeighted language hwell) where
  scalar constraint := data.scalar (code.labelAt hwell constraint)
  unary constraint := data.unary (code.labelAt hwell constraint)
  relations constraint := data.relations (code.labelAt hwell constraint)
  signature_eq constraint assignment :=
    data.signature_eq (code.labelAt hwell constraint) assignment

end SymPlGH.Bridge
