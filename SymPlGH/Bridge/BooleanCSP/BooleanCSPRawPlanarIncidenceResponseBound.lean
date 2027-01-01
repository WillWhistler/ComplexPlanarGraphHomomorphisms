module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource
public import SymPlGH.Problem.Nonplanar.NonplanarCSPResponseSize

/-! # Exact-field answer length on complete planar incidence sources -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

/-- The fixed-language coordinate-height estimate also
bounds the official statement value word on the larger physical
incidence source: the numeric code is included in its input bits. -/
theorem fixedLanguageRawPlanarIncidence_valueBitEncoding_polynomialOutputSize
    (P : Presentation 2) (language : WeightedLanguage P.K 2) :
    PolynomialOutputSize
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language)
      (valueBitEncoding P)
      (fixedLanguageRawPlanarIncidenceCSPValue P language) := by
  let C := language.answerLengthConstant P
  let S := language.answerLengthSlope P
  refine ⟨C + S + 1, 1, ?_⟩
  intro input
  have hvalue := input.val.1.valueBitEncoding_partition_size_le
    P language input.property.wellFormed
  have hcode : RawInstance.complexityBitEncoding.size input.val.1 ≤
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language).size input := by
    change RawInstance.complexityBitEncoding.size input.val.1 ≤
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding).size input.val
    rw [prodBitEncoding_size]
    omega
  change (valueBitEncoding P).size
      (input.val.1.denoteWeighted language
        input.property.wellFormed).partitionFunction ≤
    (C + S + 1) *
      ((fixedLanguageRawPlanarIncidenceSourceBitEncoding P language).size input + 1) ^ 1
  change (valueBitEncoding P).size
      (input.val.1.denoteWeighted language
        input.property.wellFormed).partitionFunction ≤
    C + S * RawInstance.complexityBitEncoding.size input.val.1 at hvalue
  simp only [pow_one]
  calc
    _ ≤ C + S * RawInstance.complexityBitEncoding.size input.val.1 := hvalue
    _ ≤ C + S *
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language).size input := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left S hcode) C
    _ ≤ (C + S + 1) *
        ((fixedLanguageRawPlanarIncidenceSourceBitEncoding P language).size input + 1) := by
      nlinarith [Nat.zero_le
        (C * (fixedLanguageRawPlanarIncidenceSourceBitEncoding P language).size input)]

end SymPlGH.Bridge
