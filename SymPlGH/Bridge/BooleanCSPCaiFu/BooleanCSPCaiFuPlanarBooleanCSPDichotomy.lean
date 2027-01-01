module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDichotomyEasyClass
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem311Encoded
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityRawIncidenceFiniteQuery
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualitySelfPlane
public import SymPlGH.Bridge.BooleanCSPRight.BooleanCSPRightEqualityDistinctPlane

/-!
# Cai–Fu and Guo–Williams on the exact planar Boolean CSP source

Cai–Fu uses the complex product and affine classes and the ordered
matchgate identities after the common Hadamard transform. The
Guo–Williams theorem restricts the same classification to symmetric
rows. Both alternatives use the original raw incidence bytes and
exact output field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Complexity

/-- The alternatives of Cai–Fu Theorem 6.1′ on the complete planar
incidence encoding of a fixed algebraic Boolean language. -/
def CaiFuPlanarBooleanCSPEncodedAlternatives
    (P : Presentation 2) (language : WeightedLanguage P.K 2) : Prop :=
  (FixedLanguageCaiFuPlanarCSPEasyClass P language ∧
    InFP (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P) (fixedLanguageRawPlanarIncidenceCSPValue P language)) ∨
  (¬ FixedLanguageCaiFuPlanarCSPEasyClass P language ∧
    FixedLanguageRawPlanarIncidenceCSPTuringHard P language)

private theorem caiFuPlanarBooleanCSPDichotomy_of_hardDirection
    (P : Presentation 2) (language : WeightedLanguage P.K 2)
    (hard : CaiFuLiteralComplexFullEncodedHardDirection P) :
    CaiFuPlanarBooleanCSPEncodedAlternatives P language := by
  have classes := fixedLanguageCaiFuPlanarCSPEasyClass_iff_checked P language
  rcases cai_fu_literal_complex_full_encoded_dichotomy P hard language with ⟨easy, fp⟩ | ⟨outside, hard⟩
  · exact Or.inl ⟨classes.mpr easy, fp⟩
  · exact Or.inr ⟨fun easy => outside (classes.mp easy), hard⟩

/-- Both EQ₂ surgeries preserve the certified raw incidence encoding
for every fixed source roster. -/
theorem right_equality_plane_surgery (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    RightEqualityPlaneSurgery P language :=
  ⟨FixedLanguageRawPlanarIncidenceSource.spliceEqualityCode_isPlane P language,
    FixedLanguageRawPlanarIncidenceSource.selfEraseEqualityCode_isPlane P language⟩

/-- The mixed, even, and odd obstructions give hardness over the
original roster and field, with no hard-direction premise. -/
theorem cai_fu_literal_complex_full_encoded_hard_direction (P : Presentation 2) :
    CaiFuLiteralComplexFullEncodedHardDirection P :=
  caiFuLiteralComplexFullEncodedHardDirection_of_equalityQuery P
    (fun Q => caiFuRightEqualityRawIncidenceFiniteQueryOfPlane Q (right_equality_plane_surgery Q _))

/-- Cai–Fu Theorem 6.1′ on a fixed algebraic Boolean roster and the
complete planar incidence encoding. -/
theorem caiFuPlanarBooleanCSPDichotomy
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    CaiFuPlanarBooleanCSPEncodedAlternatives P language :=
  caiFuPlanarBooleanCSPDichotomy_of_hardDirection P language
    (cai_fu_literal_complex_full_encoded_hard_direction P)

end SymPlGH.Bridge
