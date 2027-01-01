module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPlanarBooleanCSPDichotomy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPhysicalMatchgateRealization

/-!
# Planar Boolean CSP with the ordered weighted graph criterion

The three easy classes use the full complex coefficient formulas
and actual graph matching signatures in the common Hadamard basis.
The exact algorithms and reductions still use the original roster's
encoded input and output.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Complexity

/-- The encoded alternatives with actual ordered disk graph
realizations for Cai–Fu and Guo–Williams's matchgate class. -/
def CaiFuPlanarBooleanCSPGraphAlternatives
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  let easy := CaiFuLiteralComplexGraphEasyClass P (FixedLanguageCaiFuH2MDiskGraphClass P) language
  (easy ∧ InFP (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) (fixedLanguageRawPlanarIncidenceCSPValue P language)) ∨
  (¬ easy ∧ FixedLanguageRawPlanarIncidenceCSPTuringHard P language)

/-- The graph-matchgate form of Cai–Fu Theorem 6.1′, on the complete
encoded incidence source in the original exact algebraic field. -/
theorem caiFuPlanarBooleanCSPGraphDichotomy
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    CaiFuPlanarBooleanCSPGraphAlternatives P language :=
  caiFuLiteralComplexGraphEncodedDichotomy P (FixedLanguageCaiFuH2MDiskGraphClass P)
    (fixedLanguageCaiFuH2MDiskGraphClass_iff_chart P)
    (cai_fu_literal_complex_full_encoded_hard_direction P) language

/-- Guo–Williams Theorem 9.3 on the fixed symmetric Boolean source,
with the same ordered graph-matchgate criterion. -/
theorem guoWilliamsPlanarBooleanCSPGraphDichotomy
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (_symmetric : FixedLanguageCaiFuSymmetric language) :
    CaiFuPlanarBooleanCSPGraphAlternatives P language :=
  caiFuPlanarBooleanCSPGraphDichotomy P language

end SymPlGH.Bridge
