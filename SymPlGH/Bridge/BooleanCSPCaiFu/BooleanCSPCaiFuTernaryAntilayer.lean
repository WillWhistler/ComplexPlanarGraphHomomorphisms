module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTernaryInfiniteProbe
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPBinaryProductTypeCriterion

/-!
# Ternary tables supported on opposite middle and last bits

The D/E branches of Cai–Fu Lemma 7.2 leave an ordered ternary
table supported on two opposite layers. Its remaining four values
form a binary matrix. If that matrix has rank one, the ternary table
is a product of its two unary factors and a physical disequality
constraint. This file also exposes the exact entrywise binary
product-type criterion for the singleton-table language.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.GraphMatrix
open SymPlGH.Problem.CSP
open scoped Classical BigOperators

/-- The singleton language of an ordered binary table is the
matrix-language encoding of the same four entries. -/
theorem caiFuBinaryOneTable_eq_matrixLanguage
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K) :
    caiFuOneTableLanguage table =
      matrixLanguage (fun x y => table ![x, y]) := by
  unfold caiFuOneTableLanguage matrixLanguage
  congr 1
  funext label bits
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  simp

/-- The official product-type predicate for one ordered binary
table is exactly the determinant, diagonal-support, or
antidiagonal-support disjunction used by Cai–Fu. -/
theorem caiFuBinaryOneTable_productType_iff_entrywise
    (P : Presentation 2)
    (table : (Fin 2 → Fin 2) → P.K) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) ↔
      (table ![0, 0] * table ![1, 1] =
          table ![0, 1] * table ![1, 0] ∨
        (table ![0, 1] = 0 ∧ table ![1, 0] = 0) ∨
        (table ![0, 0] = 0 ∧ table ![1, 1] = 0)) := by
  rw [caiFuBinaryOneTable_eq_matrixLanguage P table]
  exact binaryProductType_iff_entrywise P
    (fun x y => table ![x, y])

def bitFlip (bit : Fin 2) : Fin 2 :=
  if bit = 0 then 1 else 0

private theorem bitFlip_eq_of_ne
    (first second : Fin 2) (hne : first ≠ second) :
    bitFlip second = first := by
  fin_cases first <;> fin_cases second <;>
    simp_all [bitFlip]

/-- The four potentially nonzero entries when the second and third
physical bits are unequal, viewed as a binary table on the first
and third bits. -/
def caiFuTernaryAntilayerMatrix
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) :
    Fin 2 → Fin 2 → P.K :=
  fun first third =>
    table ![first, bitFlip third, third]

/-- If the equal-bit layers vanish and the retained binary matrix
has rank one, the ordered ternary table is product type. -/
theorem caiFuTernaryAntilayer_productType_of_det
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h00 : ∀ first : Fin 2, table ![first, 0, 0] = 0)
    (h11 : ∀ first : Fin 2, table ![first, 1, 1] = 0)
    (hdet :
      caiFuTernaryAntilayerMatrix P table 0 0 *
          caiFuTernaryAntilayerMatrix P table 1 1 =
        caiFuTernaryAntilayerMatrix P table 0 1 *
          caiFuTernaryAntilayerMatrix P table 1 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let matrix := caiFuTernaryAntilayerMatrix P table
  obtain ⟨left, right, houter⟩ :=
    (binaryOuterProduct_iff_detZero P matrix).2 hdet
  let relation : BooleanPortParity 3 := ⟨1, 2, true⟩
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
  by_cases hneq : bits 1 ≠ bits 2
  · have hmatrix : table bits = matrix (bits 0) (bits 2) := by
      rw [hbits]
      change table ![bits 0, bits 1, bits 2] =
        table ![bits 0, bitFlip (bits 2), bits 2]
      rw [bitFlip_eq_of_ne (bits 1) (bits 2) hneq]
    rw [hmatrix, houter]
    simp [Fin.prod_univ_three, relation,
      BooleanPortParity.Holds, hneq]
  · have heq : bits 1 = bits 2 := by simpa using hneq
    have hzero : table bits = 0 := by
      rw [hbits]
      rw [heq]
      have hsame (first second : Fin 2) :
          table ![first, second, second] = 0 := by
        fin_cases second
        · exact h00 first
        · exact h11 first
      exact hsame (bits 0) (bits 2)
    rw [hzero]
    simp [Fin.prod_univ_three, relation,
      BooleanPortParity.Holds, heq]

/-- If only the antipodal assignments `010` and `101` may be
nonzero, the ordered ternary table is product type. -/
theorem caiFuTernary_support_010_101_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h000 : table ![0, 0, 0] = 0)
    (h001 : table ![0, 0, 1] = 0)
    (h100 : table ![1, 0, 0] = 0)
    (h110 : table ![1, 1, 0] = 0)
    (h011 : table ![0, 1, 1] = 0)
    (h111 : table ![1, 1, 1] = 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  apply caiFuAntipodalTable_fixedLanguageProductType
    P table ![0, 1, 0] ![1, 0, 1] 0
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

/-- The other antipodal support pair `001` and `110` is also
product type, including zero entries. -/
theorem caiFuTernary_support_001_110_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (h000 : table ![0, 0, 0] = 0)
    (h010 : table ![0, 1, 0] = 0)
    (h100 : table ![1, 0, 0] = 0)
    (h101 : table ![1, 0, 1] = 0)
    (h011 : table ![0, 1, 1] = 0)
    (h111 : table ![1, 1, 1] = 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  apply caiFuAntipodalTable_fixedLanguageProductType
    P table ![0, 0, 1] ![1, 1, 0] 0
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

/-- Cai–Fu Lemma 7.2's opposite-layer step. When the first-port
`D` equations have removed the equal middle/last layers, one
product-type contraction at a nonzero middle-port weight forces the
whole ternary table into product type. The three binary criterion
cases become, respectively, a rank-one opposite-layer factor or
one of the two antipodal supports. -/
theorem caiFuTernaryOppositeLayers_productType_of_middleContraction
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) (hweight : weight ≠ 0)
    (h000 : table ![0, 0, 0] = 0)
    (h100 : table ![1, 0, 0] = 0)
    (h011 : table ![0, 1, 1] = 0)
    (h111 : table ![1, 1, 1] = 0)
    (hmiddle : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table weight))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  let middle := caiFuTernaryMiddleContraction P table weight
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P middle).mp hmiddle with hdet | hdiag | hanti
  · have hmul : weight *
        (table ![0, 1, 0] * table ![1, 0, 1] -
          table ![0, 0, 1] * table ![1, 1, 0]) = 0 := by
      calc
        _ = middle ![0, 0] * middle ![1, 1] -
            middle ![0, 1] * middle ![1, 0] := by
              simp [middle, caiFuTernaryMiddleContraction,
                h000, h100, h011, h111]
              ring
        _ = 0 := sub_eq_zero.mpr hdet
    have hmatrix :
        caiFuTernaryAntilayerMatrix P table 0 0 *
            caiFuTernaryAntilayerMatrix P table 1 1 =
          caiFuTernaryAntilayerMatrix P table 0 1 *
            caiFuTernaryAntilayerMatrix P table 1 0 := by
      have hdet' := sub_eq_zero.mp
        ((mul_eq_zero.mp hmul).resolve_left hweight)
      simpa [caiFuTernaryAntilayerMatrix, bitFlip]
        using hdet'
    apply caiFuTernaryAntilayer_productType_of_det
      P table
    · intro first
      fin_cases first
      · exact h000
      · exact h100
    · intro first
      fin_cases first
      · exact h011
      · exact h111
    · exact hmatrix
  · have h001 : table ![0, 0, 1] = 0 := by
      have h := hdiag.1
      simpa [middle, caiFuTernaryMiddleContraction,
        h011] using h
    have h110 : table ![1, 1, 0] = 0 := by
      have h := hdiag.2
      have hmul : weight * table ![1, 1, 0] = 0 := by
        simpa [middle, caiFuTernaryMiddleContraction,
          h100] using h
      exact (mul_eq_zero.mp hmul).resolve_left hweight
    exact caiFuTernary_support_010_101_productType
      P table h000 h001 h100 h110 h011 h111
  · have h010 : table ![0, 1, 0] = 0 := by
      have h := hanti.1
      have hmul : weight * table ![0, 1, 0] = 0 := by
        simpa [middle, caiFuTernaryMiddleContraction,
          h000] using h
      exact (mul_eq_zero.mp hmul).resolve_left hweight
    have h101 : table ![1, 0, 1] = 0 := by
      have h := hanti.2
      simpa [middle, caiFuTernaryMiddleContraction,
        h111] using h
    exact caiFuTernary_support_001_110_productType
      P table h000 h010 h100 h101 h011 h111

/-- Two distinct normalized unary weights separate the zero and
one slices of an ordered Boolean port. -/
theorem caiFuTwoWeights_zeroSlices
    (P : Presentation 2)
    (initial final a b : P.K)
    (hab : a ≠ b)
    (ha : initial + a * final = 0)
    (hb : initial + b * final = 0) :
    initial = 0 ∧ final = 0 := by
  have hdiff : (a - b) * final = 0 := by
    calc
      _ = (initial + a * final) -
            (initial + b * final) := by ring
      _ = 0 := by rw [ha, hb]; ring
  have hfinal : final = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left
      (sub_ne_zero.mpr hab)
  have hinitial : initial = 0 := by
    simpa [hfinal] using ha
  exact ⟨hinitial, hfinal⟩

/-- Cai–Fu's first-port `D` branch for one normalized unary
weight: the diagonal entries of its binary contraction vanish. -/
def CaiFuTernaryFirstD
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (weight : P.K) : Prop :=
  caiFuFirstUnaryContraction table weight ![0, 0] = 0 ∧
    caiFuFirstUnaryContraction table weight ![1, 1] = 0

/-- Two distinct first-port `D` probes force the four entries
on the equal-middle/last layers to vanish separately. -/
theorem caiFuTernaryFirstD_twoWeights_zeroLayers
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (ha : CaiFuTernaryFirstD P table a)
    (hb : CaiFuTernaryFirstD P table b) :
    table ![0, 0, 0] = 0 ∧
      table ![1, 0, 0] = 0 ∧
      table ![0, 1, 1] = 0 ∧
      table ![1, 1, 1] = 0 := by
  have h00 := caiFuTwoWeights_zeroSlices P
    (table ![0, 0, 0]) (table ![1, 0, 0])
    a b hab ha.1 hb.1
  have h11 := caiFuTwoWeights_zeroSlices P
    (table ![0, 1, 1]) (table ![1, 1, 1])
    a b hab ha.2 hb.2
  exact ⟨h00.1, h00.2, h11.1, h11.2⟩

/-- Cai–Fu Lemma 7.2's normalized first-port `D` case. Two
distinct `D` probes, together with a product-type middle-port
contraction at either nonzero probe, force product type of the
original ternary table. -/
theorem caiFuTernaryFirstD_twoWeights_productType
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (a b : P.K) (hab : a ≠ b)
    (ha : CaiFuTernaryFirstD P table a)
    (hb : CaiFuTernaryFirstD P table b)
    (hmiddleA : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table a)))
    (hmiddleB : FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuTernaryMiddleContraction P table b))) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage table) := by
  obtain ⟨h000, h100, h011, h111⟩ :=
    caiFuTernaryFirstD_twoWeights_zeroLayers
      P table a b hab ha hb
  by_cases ha0 : a ≠ 0
  · exact caiFuTernaryOppositeLayers_productType_of_middleContraction
      P table a ha0 h000 h100 h011 h111 hmiddleA
  · have hb0 : b ≠ 0 := by
      intro hb0
      exact hab (by simp [not_not.mp ha0, hb0])
    exact caiFuTernaryOppositeLayers_productType_of_middleContraction
      P table b hb0 h000 h100 h011 h111 hmiddleB

end SymPlGH.Bridge
