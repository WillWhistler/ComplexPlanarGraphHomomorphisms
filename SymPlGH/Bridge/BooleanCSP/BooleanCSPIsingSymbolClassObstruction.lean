module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPIsingBinaryNonProduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAffineFourthPower
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedLanguageMatchgateClassBridge

/-!
# A scaled Ising symbol excludes two Cai–Fu easy classes

The fixed language may have arbitrary other ordered Boolean symbols.
One literal scaled Ising binary row already rules out product type and
the affine-polynomial class under the nondegenerate parameters.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open scoped Classical

variable (P : Presentation 2)

/-- An ordered binary signature for the scaled Ising block. -/
def scaledIsingBooleanSignature (scale z : P.K) :
    Statement.Signature P.K 2 where
  arity := 2
  table bits := scaledIsingBinaryTable P scale z (bits 0) (bits 1)

private def BooleanSignatureProductType
    (signature : Statement.Signature P.K 2) : Prop :=
  ∃ (scalar : P.K)
    (unary : Fin signature.arity → Fin 2 → P.K)
    (relations : List (BooleanPortParity signature.arity)),
    ∀ assignment : Fin signature.arity → Fin 2,
      signature.table assignment =
        scalar * (∏ port, unary port (assignment port)) *
          (if ∀ relation ∈ relations,
            relation.Holds assignment then 1 else 0)

/-- A language containing a scaled Ising symbol is not of product type. -/
theorem fixedLanguage_not_productType_of_scaledIsingSymbol
    (language : WeightedLanguage P.K 2)
    (label : Fin language.signatureCount)
    (scale z : P.K)
    (hsig : fixedLanguageSymbolSignature P language label =
      scaledIsingBooleanSignature P scale z)
    (hscale : scale ≠ 0) (hz : z ≠ 0)
    (hzz : z * z ≠ 1) :
    ¬ FixedLanguageProductType P language := by
  intro hproduct
  apply scaledIsingBinary_not_productType P scale z hscale hz hzz
  intro onlyLabel
  change Fin 1 at onlyLabel
  have hzero : onlyLabel = 0 := Subsingleton.elim _ _
  rw [hzero]
  have hlocal : BooleanSignatureProductType P
      (fixedLanguageSymbolSignature P language label) := by
    obtain ⟨scalar, unary, relations, htable⟩ := hproduct label
    exact ⟨scalar, unary, relations, htable⟩
  have htarget : BooleanSignatureProductType P
      (scaledIsingBooleanSignature P scale z) := hsig ▸ hlocal
  change BooleanSignatureProductType P
    (scaledIsingBooleanSignature P scale z)
  exact htarget

/-- The same literal symbol violates the fourth-power equation of
every Cai–Fu affine-polynomial representation. -/
theorem fixedLanguage_not_caiFuAffine_of_scaledIsingSymbol
    (language : WeightedLanguage P.K 2)
    (label : Fin language.signatureCount)
    (scale z ι : P.K)
    (hsig : fixedLanguageSymbolSignature P language label =
      scaledIsingBooleanSignature P scale z)
    (hscale : scale ≠ 0) (hz : z ≠ 0)
    (hzfour : z ^ 4 ≠ 1) (hι : ι ^ 2 = -1) :
    ¬ Nonempty (FixedLanguageCaiFuPolynomialData P language ι) := by
  rintro ⟨data⟩
  have harity : 2 = language.arity label :=
    (congrArg Statement.Signature.arity hsig).symm
  let first : Fin (language.arity label) → Fin 2 := fun _ => 0
  let second : Fin (language.arity label) → Fin 2 :=
    fun port => if Fin.cast harity.symm port = 0 then 0 else 1
  have hfirstValue : language.signature label first = scale := by
    have hentry :=
      SymPlGH.Problem.Holographic.signatureTable_cast_congr
        (fixedLanguageSymbolSignature P language label)
        (scaledIsingBooleanSignature P scale z) hsig
        harity rfl (fun _ => 0)
    simpa [first, fixedLanguageSymbolSignature,
      scaledIsingBooleanSignature,
      scaledIsingBinaryTable] using hentry
  have hsecondValue : language.signature label second = scale * z := by
    have hentry :=
      SymPlGH.Problem.Holographic.signatureTable_cast_congr
        (fixedLanguageSymbolSignature P language label)
        (scaledIsingBooleanSignature P scale z) hsig
        harity rfl (fun port => if port = 0 then 0 else 1)
    simpa [second, fixedLanguageSymbolSignature,
      scaledIsingBooleanSignature,
      scaledIsingBinaryTable] using hentry
  have hfirst : language.signature label first ≠ 0 := by
    rw [hfirstValue]
    exact hscale
  have hsecond : language.signature label second ≠ 0 := by
    rw [hsecondValue]
    exact mul_ne_zero hscale hz
  have heq := caiFuPolynomial_nonzero_entries_equal_fourthPower
    P language data hι label first second hfirst hsecond
  rw [hfirstValue, hsecondValue] at heq
  have hmul : scale ^ 4 * 1 = scale ^ 4 * z ^ 4 := by
    calc
      scale ^ 4 * 1 = scale ^ 4 := by ring
      _ = (scale * z) ^ 4 := heq
      _ = scale ^ 4 * z ^ 4 := mul_pow scale z 4
  exact hzfour ((mul_left_cancel₀ (pow_ne_zero 4 hscale) hmul).symm)

/-- A single nondegenerate scaled Ising symbol excludes both easy
classes on an arbitrary surrounding Boolean language. -/
theorem fixedLanguage_scaledIsingSymbol_excludes_product_affine
    (language : WeightedLanguage P.K 2)
    (label : Fin language.signatureCount)
    (scale z : P.K)
    (hsig : fixedLanguageSymbolSignature P language label =
      scaledIsingBooleanSignature P scale z)
    (hscale : scale ≠ 0) (hz : z ≠ 0)
    (hzfour : z ^ 4 ≠ 1) :
    ¬ FixedLanguageProductType P language ∧
      ∀ ι : P.K, ι ^ 2 = -1 →
        ¬ Nonempty (FixedLanguageCaiFuPolynomialData P language ι) := by
  have hzz : z * z ≠ 1 := by
    intro heq
    apply hzfour
    calc
      z ^ 4 = (z * z) ^ 2 := by ring
      _ = 1 := by rw [heq]; ring
  exact ⟨fixedLanguage_not_productType_of_scaledIsingSymbol
      P language label scale z hsig hscale hz hzz,
    fun ι hι =>
      fixedLanguage_not_caiFuAffine_of_scaledIsingSymbol
        P language label scale z ι hsig hscale hz hzfour hι⟩

end SymPlGH.Bridge
