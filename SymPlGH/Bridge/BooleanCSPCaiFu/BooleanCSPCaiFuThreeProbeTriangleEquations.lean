module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCubeWeights

/-!
# Cai–Fu Lemma 7.7 triangle-branch scalar equations

After the three E conditions and two determinant roots at each
physical port, the paper obtains equations (7.48) and (7.49) for
the normalized all-zero and all-one values Y and Z. Their only
solutions are the degenerate value 1 and the exceptional value -2.
This file checks that exact elimination without division.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

variable {K : Type} [Field K]

/-- Equations (7.48) and (7.49) have only the two equal-coordinate
solutions used in the triangle branch of Cai–Fu Lemma 7.7. -/
theorem caiFuThreeProbe_triangleScalarSolutions
    (omega Y Z : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (h48 : Y * Z + Z - 2 = 0)
    (h49 :
      Y - 1 + (1 - Y * Z) * omega +
        (Z - 1) * omega ^ 2 = 0) :
    (Y = 1 ∧ Z = 1) ∨
      (Y = -2 ∧ Z = -2) := by
  have hYZ : Y = Z := by
    apply sub_eq_zero.mp
    linear_combination h49 - (Z - 1) * hpoly +
      omega * h48
  have hfactor : (Y - 1) * (Y + 2) = 0 := by
    rw [← hYZ] at h48
    linear_combination h48
  rcases mul_eq_zero.mp hfactor with hone | hminus
  · have hY : Y = 1 := sub_eq_zero.mp hone
    exact Or.inl ⟨hY, hYZ.symm ▸ hY⟩
  · have hY : Y = -2 := by
      apply eq_neg_iff_add_eq_zero.mpr
      exact hminus
    exact Or.inr ⟨hY, hYZ.symm ▸ hY⟩

/-- The symmetric triangle table with arbitrary all-zero and
all-one entries; its six mixed entries are one. -/
def caiFuThreeProbeTriangleSymmetric
    (Y Z : K) (bits : Fin 3 → Fin 2) : K :=
  if booleanHammingWeight bits = 0 then Y
  else if booleanHammingWeight bits = 3 then Z
  else 1

/-- The three unary factors in the paper's triangle branch. -/
def caiFuThreeProbeTriangleNormalForm
    (scalar x y z Y Z : K)
    (bits : Fin 3 → Fin 2) : K :=
  scalar *
    (if bits 0 = 0 then -x else 1) *
    (if bits 1 = 0 then -y else 1) *
    (if bits 2 = 0 then -z else 1) *
    caiFuThreeProbeTriangleSymmetric Y Z bits

/-- The Y=Z=1 branch is an ordinary product of three unary
tables and hence belongs to the official product-type class. -/
theorem caiFuThreeProbeTriangleNormalForm_one_productType
    (P : Presentation 2)
    (scalar x y z : P.K) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeTriangleNormalForm
          scalar x y z 1 1)) := by
  apply (caiFuOneTable_productType_iff_signature P _).2
  refine ⟨scalar,
    (fun port bit =>
      if port = 0 then (if bit = 0 then -x else 1)
      else if port = 1 then (if bit = 0 then -y else 1)
      else (if bit = 0 then -z else 1)),
    [], ?_⟩
  intro bits
  simp [caiFuThreeProbeTriangleNormalForm,
    caiFuThreeProbeTriangleSymmetric,
    Fin.prod_univ_three]
  split_ifs <;> ring

/-- Once the normalized triangle table is known, the two paper
equations and non-product premise force the exceptional
`[-2,1,1,-2]` table exactly. -/
theorem caiFuThreeProbe_triangleExceptional_of_equations
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega scalar x y z Y Z : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (h48 : Y * Z + Z - 2 = 0)
    (h49 : Y - 1 + (1 - Y * Z) * omega +
      (Z - 1) * omega ^ 2 = 0)
    (htable : table =
      caiFuThreeProbeTriangleNormalForm
        scalar x y z Y Z)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    Y = -2 ∧ Z = -2 ∧
      table = caiFuThreeProbeTriangleNormalForm
        scalar x y z (-2) (-2) := by
  rcases caiFuThreeProbe_triangleScalarSolutions
      omega Y Z hpoly h48 h49 with
      ⟨hY, hZ⟩ | ⟨hY, hZ⟩
  · exfalso
    apply hnot
    rw [htable, hY, hZ]
    exact caiFuThreeProbeTriangleNormalForm_one_productType
      P scalar x y z
  · exact ⟨hY, hZ, by simpa [hY, hZ] using htable⟩

/-- Exact first-port determinant of the normalized triangle table.
At weight `x*t`, the nonzero scalar factor is separated from the
quadratic appearing in Cai–Fu equation (7.49). -/
theorem caiFuThreeProbeTriangle_firstDet
    (P : Presentation 2)
    (scalar x y z Y Z t : P.K) :
    caiFuTernaryFirstDet
        (caiFuThreeProbeTriangleNormalForm
          scalar x y z Y Z) (x * t) =
      scalar ^ 2 * y * z * x ^ 2 *
        ((Y - 1) + (1 - Y * Z) * t +
          (Z - 1) * t ^ 2) := by
  simp [caiFuTernaryFirstDet,
    caiFuFirstUnaryContraction,
    caiFuThreeProbeTriangleNormalForm,
    caiFuThreeProbeTriangleSymmetric,
    booleanHammingWeight, Fin.sum_univ_three]
  ring

/-- A primitive cube root of unity differs from its square. -/
theorem caiFuCubeRoot_ne_square
    [CharZero K]
    (omega : K)
    (hpoly : omega ^ 2 + omega + 1 = 0) :
    omega ≠ omega ^ 2 := by
  intro heq
  have hmul : omega * (omega - 1) = 0 := by
    linear_combination heq.symm
  rcases mul_eq_zero.mp hmul with hzero | hone
  · exact (caiFuCubeRoot_ne_zero omega hpoly) hzero
  · have hω : omega = 1 := sub_eq_zero.mp hone
    rw [hω] at hpoly
    norm_num at hpoly

/-- The two nontrivial determinant probes force the triangle
equations (7.48) and (7.49), and non-product type removes the
degenerate solution. This proves the determinant part of the
`{b,c,d}` triangle branch once its E-pattern normal form is known. -/
theorem caiFuThreeProbe_triangleExceptional_of_twoDets
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega scalar x y z Y Z : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hscalar : scalar ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (htable : table =
      caiFuThreeProbeTriangleNormalForm
        scalar x y z Y Z)
    (hdetOne :
      caiFuTernaryFirstDet table (x * omega) = 0)
    (hdetTwo :
      caiFuTernaryFirstDet table (x * omega ^ 2) = 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table)) :
    Y = -2 ∧ Z = -2 ∧
      table = caiFuThreeProbeTriangleNormalForm
        scalar x y z (-2) (-2) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  have hcoef : scalar ^ 2 * y * z * x ^ 2 ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 2 hscalar) hy) hz)
      (pow_ne_zero 2 hx)
  have h49 :
      Y - 1 + (1 - Y * Z) * omega +
        (Z - 1) * omega ^ 2 = 0 := by
    have h := hdetOne
    rw [htable, caiFuThreeProbeTriangle_firstDet] at h
    exact (mul_eq_zero.mp h).resolve_left hcoef
  have hfour : (omega ^ 2) ^ 2 = omega := by
    calc
      _ = omega ^ 4 := by ring
      _ = omega := by
        have hthree := caiFuCubeRoot_pow_three omega hpoly
        calc
          _ = omega ^ 3 * omega := by ring
          _ = omega := by rw [hthree]; ring
  have h49swap :
      Y - 1 + (1 - Y * Z) * omega ^ 2 +
        (Z - 1) * omega = 0 := by
    have h := hdetTwo
    rw [htable, caiFuThreeProbeTriangle_firstDet] at h
    have hraw := (mul_eq_zero.mp h).resolve_left hcoef
    rw [hfour] at hraw
    exact hraw
  have hdiff :
      (omega - omega ^ 2) *
        ((1 - Y * Z) - (Z - 1)) = 0 := by
    linear_combination h49 - h49swap
  have hω : omega - omega ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (caiFuCubeRoot_ne_square omega hpoly)
  have h48 : Y * Z + Z - 2 = 0 := by
    have hright := (mul_eq_zero.mp hdiff).resolve_left hω
    linear_combination -hright
  exact caiFuThreeProbe_triangleExceptional_of_equations
    P table omega scalar x y z Y Z
    hpoly h48 h49 htable hnot

end SymPlGH.Bridge
