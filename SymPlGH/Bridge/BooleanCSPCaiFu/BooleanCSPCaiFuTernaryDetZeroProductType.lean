module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryPivot
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryTensorProductType
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroFirstSlice

/-!
# The determinant-zero branch of the ternary base

Three distinct singular first-port contractions yield the rank-one
matrix-pencil equations. This file completes their product-type
consequence for every first-slice support pattern. The zero slice
uses one nonzero-weight contraction; any nonzero first slice uses
the transported unary tensor factor and two contractions at its
physical unary port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

/-- A nonzero Boolean unary cannot vanish against two distinct
normalized weights, regardless of which of its two entries is
nonzero. -/
theorem caiFuUnary_twoWeights_someNonzero_of_nonzero
    (P : Presentation 2)
    (unary : Fin 2 → P.K)
    (a b : P.K) (hab : a ≠ b)
    (hunary : unary 0 ≠ 0 ∨ unary 1 ≠ 0) :
    unary 0 + a * unary 1 ≠ 0 ∨
      unary 0 + b * unary 1 ≠ 0 := by
  by_cases ha : unary 0 + a * unary 1 ≠ 0
  · exact Or.inl ha
  right
  intro hb
  have ha0 : unary 0 + a * unary 1 = 0 := by
    simpa using ha
  have hdiff : (a - b) * unary 1 = 0 := by
    calc
      _ = (unary 0 + a * unary 1) -
            (unary 0 + b * unary 1) := by ring
      _ = 0 := by rw [ha0, hb]; ring
  have hone : unary 1 = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr hab)
  have hzero : unary 0 = 0 := by
    simpa only [hone, mul_zero, add_zero] using ha0
  rcases hunary with hzero' | hone'
  · exact hzero' hzero
  · exact hone' hone

/-- For a nonzero first binary slice, the rank-one pencil
coefficient equations and two product-type contractions at each
candidate factor port force product type of the ternary table. -/
theorem caiFuTernaryFirstDet_coefficients_productType_of_nonzero_firstSlice
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K)
    (hab : a ≠ b)
    (hnonzero : ∃ row column : Fin 2,
      table (Fin.cons 0 ![row, column]) ≠ 0)
    (hcoeff0 : caiFuTernaryFirstDetCoeff0 table = 0)
    (hcoeff1 : caiFuTernaryFirstDetCoeff1 table = 0)
    (hcoeff2 : caiFuTernaryFirstDetCoeff2 table = 0)
    (hlastA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table a)))
    (hlastB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table b)))
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  rcases caiFuTernaryFirstDet_tensorFactor_of_nonzero_firstSlice
      table hnonzero hcoeff0 hcoeff1 hcoeff2 with
    ⟨unary, binary, hfactor⟩ |
      ⟨unary, binary, hfactor⟩
  · obtain ⟨row, column, hentry⟩ := hnonzero
    have hunc : unary column ≠ 0 := by
      intro hzero
      have hvalue := hfactor (Fin.cons 0 ![row, column])
      simp [hzero] at hvalue
      exact hentry hvalue
    have hunary : unary 0 ≠ 0 ∨ unary 1 ≠ 0 := by
      fin_cases column
      · exact Or.inl hunc
      · exact Or.inr hunc
    rcases caiFuUnary_twoWeights_someNonzero_of_nonzero
        P unary a b hab hunary with hscale | hscale
    · exact caiFuTernaryLastUnary_productType_of_contraction
        P table unary binary hfactor a hscale hlastA
    · exact caiFuTernaryLastUnary_productType_of_contraction
        P table unary binary hfactor b hscale hlastB
  · obtain ⟨row, column, hentry⟩ := hnonzero
    have hunr : unary row ≠ 0 := by
      intro hzero
      have hvalue := hfactor (Fin.cons 0 ![row, column])
      simp [hzero] at hvalue
      exact hentry hvalue
    have hunary : unary 0 ≠ 0 ∨ unary 1 ≠ 0 := by
      fin_cases row
      · exact Or.inl hunr
      · exact Or.inr hunr
    rcases caiFuUnary_twoWeights_someNonzero_of_nonzero
        P unary a b hab hunary with hscale | hscale
    · exact caiFuTernaryMiddleUnary_productType_of_contraction
        P table unary binary hfactor a hscale hmiddleA
    · exact caiFuTernaryMiddleUnary_productType_of_contraction
        P table unary binary hfactor b hscale hmiddleB

/-- The first-port rank-one pencil coefficient branch, without
a nonzero-corner assumption. The first-port product-type premises
cover the zero first-slice case; the other two ports cover the
tensor-factor case. -/
theorem caiFuTernaryFirstDet_coefficients_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K)
    (hab : a ≠ b)
    (hcoeff0 : caiFuTernaryFirstDetCoeff0 table = 0)
    (hcoeff1 : caiFuTernaryFirstDetCoeff1 table = 0)
    (hcoeff2 : caiFuTernaryFirstDetCoeff2 table = 0)
    (hfirstA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table a)))
    (hfirstB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table b)))
    (hlastA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table a)))
    (hlastB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table b)))
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  by_cases hzero : ∀ row column : Fin 2,
      table (Fin.cons 0 ![row, column]) = 0
  · have hzero' : ∀ suffix : Fin 2 → Fin 2,
        table (Fin.cons 0 suffix) = 0 := by
      intro suffix
      have hsuffix : suffix = ![suffix 0, suffix 1] := by
        funext port
        fin_cases port <;> rfl
      rw [hsuffix]
      exact hzero (suffix 0) (suffix 1)
    by_cases ha : a ≠ 0
    · exact caiFuZeroFirstSlice_productType
        P table a ha hzero' hfirstA
    · have hb : b ≠ 0 := by
        intro hb0
        exact hab (by simp [not_not.mp ha, hb0])
      exact caiFuZeroFirstSlice_productType
        P table b hb hzero' hfirstB
  · have hnonzero : ∃ row column : Fin 2,
        table (Fin.cons 0 ![row, column]) ≠ 0 := by
      push Not at hzero
      exact hzero
    exact caiFuTernaryFirstDet_coefficients_productType_of_nonzero_firstSlice
      P table a b hab hnonzero
      hcoeff0 hcoeff1 hcoeff2
      hlastA hlastB hmiddleA hmiddleB

/-- The finite-weight determinant-zero branch of Cai–Fu Lemma
7.3, including every first-slice support pattern. -/
theorem caiFuTernaryFirstDet_threeWeights_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b c : P.K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdetA : caiFuTernaryFirstDet table a = 0)
    (hdetB : caiFuTernaryFirstDet table b = 0)
    (hdetC : caiFuTernaryFirstDet table c = 0)
    (hfirstA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table a)))
    (hfirstB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuFirstUnaryContraction table b)))
    (hlastA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table a)))
    (hlastB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryLastContraction P table b)))
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨hcoeff0, hcoeff1, hcoeff2⟩ :=
    caiFuTernaryFirstDet_threeWeights_coefficients
      table a b c hab hac hbc hdetA hdetB hdetC
  exact caiFuTernaryFirstDet_coefficients_productType
    P table a b hab hcoeff0 hcoeff1 hcoeff2
    hfirstA hfirstB hlastA hlastB hmiddleA hmiddleB

end SymPlGH.Bridge
