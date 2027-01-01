module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryAntilayer

/-!
# The equal-layer branch of the ternary product-type base

Two first-port `E` probes remove the entries whose second and
third bits differ. The four remaining values form a binary table
on the first and third ports. The middle-port product-type
criterion then gives a rank-one equal-layer factor or one of two
antipodal supports. This is the symmetric companion of the
checked first-port `D` branch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- The four entries on the equal-middle/last-bit layers. -/
def caiFuTernaryEqualLayerMatrix
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    Fin 2 → Fin 2 → P.K :=
  fun first third => table ![first, third, third]

/-- A rank-one table on the equal-bit layers is a product of
unaries on the first and third ports with physical equality of
the second and third ports. -/
theorem caiFuTernaryEqualLayer_productType_of_det
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h01 : ∀ first : Fin 2, table ![first, 0, 1] = 0)
    (h10 : ∀ first : Fin 2, table ![first, 1, 0] = 0)
    (hdet :
      caiFuTernaryEqualLayerMatrix P table 0 0 *
          caiFuTernaryEqualLayerMatrix P table 1 1 =
        caiFuTernaryEqualLayerMatrix P table 0 1 *
          caiFuTernaryEqualLayerMatrix P table 1 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let matrix := caiFuTernaryEqualLayerMatrix P table
  obtain ⟨left, right, houter⟩ :=
    (binaryOuterProduct_iff_detZero P matrix).2 hdet
  let relation : BooleanPortParity 3 := ⟨1, 2, false⟩
  intro label
  change ∃ (scalar : P.K) (unary : Fin 3 → Fin 2 → P.K)
      (relations : List (BooleanPortParity 3)),
    ∀ bits : Fin 3 → Fin 2,
      table bits =
        scalar * (∏ port, unary port (bits port)) *
          (if ∀ item ∈ relations,
            item.Holds bits then 1 else 0)
  refine ⟨1,
    (fun port colour =>
      if port = 0 then left colour
      else if port = 1 then 1 else right colour),
    [relation], ?_⟩
  intro bits
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  by_cases heq : bits 1 = bits 2
  · have hmatrix : table bits = matrix (bits 0) (bits 2) := by
      rw [hbits, heq]
      rfl
    rw [hmatrix, houter]
    simp [Fin.prod_univ_three, relation,
      BooleanPortParity.Holds, heq]
  · have hzero : table bits = 0 := by
      rw [hbits]
      have hne (first second third : Fin 2)
          (h : second ≠ third) :
          table ![first, second, third] = 0 := by
        fin_cases second <;> fin_cases third
        · exact False.elim (h rfl)
        · exact h01 first
        · exact h10 first
        · exact False.elim (h rfl)
      exact hne (bits 0) (bits 1) (bits 2) heq
    rw [hzero]
    simp [Fin.prod_univ_three, relation,
      BooleanPortParity.Holds, heq]

/-- The antipodal support pair `000` and `111` belongs to the
official product-type class, including zero values. -/
theorem caiFuTernary_support_000_111_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h001 : table ![0, 0, 1] = 0)
    (h010 : table ![0, 1, 0] = 0)
    (h011 : table ![0, 1, 1] = 0)
    (h100 : table ![1, 0, 0] = 0)
    (h101 : table ![1, 0, 1] = 0)
    (h110 : table ![1, 1, 0] = 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  apply caiFuAntipodalTable_fixedLanguageProductType
    P table ![0, 0, 0] ![1, 1, 1] 0
  · intro port
    fin_cases port <;> decide
  · intro bits hne
    have hbits : bits = ![bits 0, bits 1, bits 2] := by
      funext port
      fin_cases port <;> rfl
    generalize hx : bits 0 = x at *
    generalize hy : bits 1 = y at *
    generalize hz : bits 2 = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all

/-- The other equal-layer antipodal pair `011` and `100` is
product type. -/
theorem caiFuTernary_support_011_100_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h000 : table ![0, 0, 0] = 0)
    (h001 : table ![0, 0, 1] = 0)
    (h010 : table ![0, 1, 0] = 0)
    (h101 : table ![1, 0, 1] = 0)
    (h110 : table ![1, 1, 0] = 0)
    (h111 : table ![1, 1, 1] = 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  apply caiFuAntipodalTable_fixedLanguageProductType
    P table ![0, 1, 1] ![1, 0, 0] 0
  · intro port
    fin_cases port <;> decide
  · intro bits hne
    have hbits : bits = ![bits 0, bits 1, bits 2] := by
      funext port
      fin_cases port <;> rfl
    generalize hx : bits 0 = x at *
    generalize hy : bits 1 = y at *
    generalize hz : bits 2 = z at *
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all

/-- With the opposite-bit layers removed, one product-type
middle-port contraction at a nonzero weight forces product type
of the ternary source. -/
theorem caiFuTernaryEqualLayers_productType_of_middleContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0)
    (h001 : table ![0, 0, 1] = 0)
    (h101 : table ![1, 0, 1] = 0)
    (h010 : table ![0, 1, 0] = 0)
    (h110 : table ![1, 1, 0] = 0)
    (hmiddle : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table weight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let middle := caiFuTernaryMiddleContraction P table weight
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P middle).mp hmiddle with hdet | hdiag | hanti
  · have hmul : weight *
        (table ![0, 0, 0] * table ![1, 1, 1] -
          table ![0, 1, 1] * table ![1, 0, 0]) = 0 := by
      calc
        _ = middle ![0, 0] * middle ![1, 1] -
            middle ![0, 1] * middle ![1, 0] := by
              simp [middle, caiFuTernaryMiddleContraction,
                h001, h101, h010, h110]
              ring
        _ = 0 := sub_eq_zero.mpr hdet
    have hmatrix :
        caiFuTernaryEqualLayerMatrix P table 0 0 *
            caiFuTernaryEqualLayerMatrix P table 1 1 =
          caiFuTernaryEqualLayerMatrix P table 0 1 *
            caiFuTernaryEqualLayerMatrix P table 1 0 := by
      have hdet' := sub_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_left hweight)
      exact hdet'
    apply caiFuTernaryEqualLayer_productType_of_det
      P table
    · intro first
      fin_cases first
      · exact h001
      · exact h101
    · intro first
      fin_cases first
      · exact h010
      · exact h110
    · exact hmatrix
  · have h011 : table ![0, 1, 1] = 0 := by
      have h := hdiag.1
      have hmul : weight * table ![0, 1, 1] = 0 := by
        simpa [middle, caiFuTernaryMiddleContraction,
          h001] using h
      exact (mul_eq_zero.mp hmul).resolve_left hweight
    have h100 : table ![1, 0, 0] = 0 := by
      have h := hdiag.2
      simpa [middle, caiFuTernaryMiddleContraction,
        h110] using h
    exact caiFuTernary_support_000_111_productType
      P table h001 h010 h011 h100 h101 h110
  · have h000 : table ![0, 0, 0] = 0 := by
      have h := hanti.1
      simpa [middle, caiFuTernaryMiddleContraction,
        h010] using h
    have h111 : table ![1, 1, 1] = 0 := by
      have h := hanti.2
      have hmul : weight * table ![1, 1, 1] = 0 := by
        simpa [middle, caiFuTernaryMiddleContraction,
          h101] using h
      exact (mul_eq_zero.mp hmul).resolve_left hweight
    exact caiFuTernary_support_011_100_productType
      P table h000 h001 h010 h101 h110 h111

/-- Cai–Fu's first-port `E` branch for one normalized probe:
the off-diagonal entries of its binary contraction vanish. -/
def CaiFuTernaryFirstE
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuFirstUnaryContraction table weight ![0, 1] = 0 ∧
    caiFuFirstUnaryContraction table weight ![1, 0] = 0

/-- Two distinct `E` probes remove every opposite-bit layer
entry of the ternary source. -/
theorem caiFuTernaryFirstE_twoWeights_zeroLayers
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (ha : CaiFuTernaryFirstE P table a)
    (hb : CaiFuTernaryFirstE P table b) :
    table ![0, 0, 1] = 0 ∧
      table ![1, 0, 1] = 0 ∧
      table ![0, 1, 0] = 0 ∧
      table ![1, 1, 0] = 0 := by
  have h01 := caiFuTwoWeights_zeroSlices P
    (table ![0, 0, 1]) (table ![1, 0, 1])
    a b hab ha.1 hb.1
  have h10 := caiFuTwoWeights_zeroSlices P
    (table ![0, 1, 0]) (table ![1, 1, 0])
    a b hab ha.2 hb.2
  exact ⟨h01.1, h01.2, h10.1, h10.2⟩

/-- Cai–Fu Lemma 7.2's normalized first-port `E` case. -/
theorem caiFuTernaryFirstE_twoWeights_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (ha : CaiFuTernaryFirstE P table a)
    (hb : CaiFuTernaryFirstE P table b)
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨h001, h101, h010, h110⟩ :=
    caiFuTernaryFirstE_twoWeights_zeroLayers
      P table a b hab ha hb
  by_cases ha0 : a ≠ 0
  · exact caiFuTernaryEqualLayers_productType_of_middleContraction
      P table a ha0 h001 h101 h010 h110 hmiddleA
  · have hb0 : b ≠ 0 := by
      intro hb0
      exact hab (by simp [not_not.mp ha0, hb0])
    exact caiFuTernaryEqualLayers_productType_of_middleContraction
      P table b hb0 h001 h101 h010 h110 hmiddleB

end SymPlGH.Bridge
