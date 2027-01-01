module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFieldInvariantFullEncodedDichotomy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardMatchgateIdentities
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLiteralAffineLanguage
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuProductFieldReflection

/-!
# The classes in Cai–Fu's algebraic formulation

Each symbol is interpreted as an ordered complex-valued table.
Definition 2.10 uses the literal complex fourth root, and the
matchgate branch uses (2.5) after the full Hadamard transform.
The original presentation still encodes all input and output values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsBinaryProductType IsCFGWBinaryAffine HasBinaryMatchgateIdentities)

/-- A single class contains the whole ordered language, as in
Cai–Fu Theorem 6.1′. The matchgate class is written using its ordered
identities in the full Hadamard basis. -/
def FixedLanguageCaiFuPlanarCSPEasyClass
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  (∀ label : Fin language.signatureCount, IsBinaryProductType
    ((fixedLanguageSymbolSignature P language label).map (presentationComplexEmbedding P))) ∨
  (∀ label : Fin language.signatureCount, IsCFGWBinaryAffine Complex.I
    ((fixedLanguageSymbolSignature P language label).map (presentationComplexEmbedding P))) ∨
  (∀ label : Fin language.signatureCount, HasBinaryMatchgateIdentities
    ((⟨language.arity label, caiFuFullHadamard (language.signature label)⟩ :
      SymPlGH.Statement.Signature P.K 2).map (presentationComplexEmbedding P)))

/-- The original-field product evaluator, literal complex affine
certificate, and bordered-chart evaluator are applicable on exactly
the three complex table classes of the dichotomy. -/
theorem fixedLanguageCaiFuPlanarCSPEasyClass_iff_checked
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    FixedLanguageCaiFuPlanarCSPEasyClass P language ↔
      FixedLanguageCaiFuLiteralComplexCheckedEasyClass P language := by
  unfold FixedLanguageCaiFuPlanarCSPEasyClass FixedLanguageCaiFuLiteralComplexCheckedEasyClass
  apply or_congr
  · exact forall_congr' (fun label => binaryProductType_map_iff
      (presentationComplexEmbedding P) (fixedLanguageSymbolSignature P language label))
  · apply or_congr (fixedLanguageCaiFuComplexAffine_iff_coefficientClass P language).symm
    exact (forall_congr' (fun label => hasBinaryMatchgateIdentities_map_iff
        (presentationComplexEmbedding P)
        (⟨language.arity label, caiFuFullHadamard (language.signature label)⟩ :
          SymPlGH.Statement.Signature P.K 2))).trans
      (fixedLanguageCaiFuH2MIdentityClass_iff_chart P language)

end SymPlGH.Bridge
