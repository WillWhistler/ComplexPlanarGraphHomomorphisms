module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryProjectiveDE

/-!
# Five normalized probes force ternary product type

Every product-type ordered Boolean binary table is in one of the
three exact Cai–Fu cases: determinant zero, diagonal support, or
antidiagonal support. Five pairwise distinct normalized unary
weights give either two D cases, two E cases, or three determinant
cases at the first physical port. The checked Lemmas 7.2 and 7.3
branches then make the original ternary table product type. This is
the all-finite normalized form of Cai–Fu Lemma 7.4.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

set_option maxRecDepth 8192

/-- In any five-colouring with three colours, either colour zero
or colour one appears twice, or colour two appears three times. -/
theorem caiFuFiveThreeColour_pigeonhole :
    ∀ colour : Fin 5 → Fin 3,
      (∃ i j : Fin 5,
        i ≠ j ∧ colour i = 0 ∧ colour j = 0) ∨
      (∃ i j : Fin 5,
        i ≠ j ∧ colour i = 1 ∧ colour j = 1) ∨
      (∃ i j k : Fin 5,
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        colour i = 2 ∧ colour j = 2 ∧ colour k = 2) := by
  decide

/-- The official binary product-type criterion classifies one
first-port normalized ternary contraction as a determinant, D,
or E case, with exact physical second/third port order. -/
theorem caiFuTernaryFirstContraction_productCases
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table weight))) :
    caiFuTernaryFirstDet table weight = 0 ∨
      CaiFuTernaryFirstD P table weight ∨
      CaiFuTernaryFirstE P table weight := by
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuFirstUnaryContraction table weight)).mp
      hproduct with hdet | hE | hD
  · left
    exact sub_eq_zero.mpr hdet
  · exact Or.inr (Or.inr hE)
  · exact Or.inr (Or.inl hD)

end SymPlGH.Bridge
