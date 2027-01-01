module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPlanarBooleanCSPDichotomy
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineSectionRootRatios
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuH2MChartClass
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPGuoWilliamsTwoSymbolObstruction
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIsingSymbolClassObstruction
/-!
# Boolean side-language consequences of Cai–Fu and Guo–Williams

The Gram binary and unary give a symmetric hard language on
its complete plane incidence encoding. The scaled Ising symbol reduces
the classification to the common Hadamard class.
Both results use the original coefficient field for oracle answers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH Statement Problem Complexity
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

variable (P : Presentation 2)

private theorem scaledIsing_no_literalAffine
    (L : WeightedLanguage P.K 2) (label : Fin L.signatureCount) (scale z : P.K)
    (table : fixedLanguageSymbolSignature P L label = scaledIsingBooleanSignature P scale z)
    (hscale : scale ≠ 0) (hz : z ≠ 0) (hzfour : z ^ 4 ≠ 1) :
    ¬ Nonempty (FixedLanguageCaiFuComplexAffineData P L) := by
  intro affine
  have h := (fixedLanguageCaiFuComplexAffine_iff_coefficientClass P L).mp affine label
  rw [table] at h
  let f := (scaledIsingBooleanSignature P scale z).table
  let diagonal : Fin 2 → Fin 2 := fun _ => 0
  let offDiagonal : Fin 2 → Fin 2 := fun i => i
  have onValue : f diagonal = scale := by
    simp [f, diagonal, scaledIsingBooleanSignature, scaledIsingBinaryTable]
  have offValue : f offDiagonal = scale * z := by
    simp [f, offDiagonal, scaledIsingBooleanSignature, scaledIsingBinaryTable]
  have hpowers := caiFuLiteralComplexAffine_nonzeroEntries_equal_fourthPower
    (presentationComplexEmbedding P) f h offDiagonal diagonal
    (offValue ▸ mul_ne_zero hscale hz) (onValue ▸ hscale)
  rw [offValue, onValue, mul_pow] at hpowers
  exact hzfour (mul_left_cancel₀ (pow_ne_zero 4 hscale)
    (hpowers.trans (mul_one _).symm))

/-- An original nondegenerate scaled Ising symbol leaves the common
Hadamard chart as the sole tractable class. The alternative is adaptive
hardness on the same ordered Boolean roster. -/
theorem fixedLanguage_scaledIsingSymbol_chart_or_turingHard
    (L : WeightedLanguage P.K 2) (label : Fin L.signatureCount) (scale z : P.K)
    (table : fixedLanguageSymbolSignature P L label = scaledIsingBooleanSignature P scale z)
    (hscale : scale ≠ 0) (hz : z ≠ 0) (hzfour : z ^ 4 ≠ 1) :
    (FixedLanguageCaiFuH2MChartClass P L ∧
      InFP (fixedLanguageRawPlanarIncidenceSourceBitEncoding P L)
        (valueBitEncoding P) (fixedLanguageRawPlanarIncidenceCSPValue P L)) ∨
    (¬ FixedLanguageCaiFuH2MChartClass P L ∧ FixedLanguageRawPlanarIncidenceCSPTuringHard P L) := by
  have alternatives : FixedLanguageCaiFuPlanarCSPEasyClass P L ↔
      FixedLanguageCaiFuH2MChartClass P L := by
    rw [fixedLanguageCaiFuPlanarCSPEasyClass_iff_checked]
    constructor
    · rintro (product | affine | chart)
      · exact ((fixedLanguage_scaledIsingSymbol_excludes_product_affine
          P L label scale z table hscale hz hzfour).1 product).elim
      · exact (scaledIsing_no_literalAffine P L label scale z table hscale hz hzfour affine).elim
      · exact chart
    · intro chart
      exact Or.inr (Or.inr chart)
  rcases caiFuPlanarBooleanCSPDichotomy P L with ⟨easy, fp⟩ | ⟨outside, hard⟩
  · exact Or.inl ⟨alternatives.mp easy, fp⟩
  · exact Or.inr ⟨fun chart => outside (alternatives.mpr chart), hard⟩

end SymPlGH.Bridge
