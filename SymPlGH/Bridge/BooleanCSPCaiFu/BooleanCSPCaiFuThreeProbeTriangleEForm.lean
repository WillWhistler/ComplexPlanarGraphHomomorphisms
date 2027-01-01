module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTriangleEquations

/-!
# Three E contractions yield the triangle normal form

In the {b,c,d} triangle branch of Cai–Fu Lemma 7.7, each physical
port has one E condition. Their six zero equations make all six
mixed entries equal after three one-port factors [-x,1],
[-y,1], and [-z,1]. The non-product premise keeps that common
mixed value nonzero. This file gives the exact ordered table form.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical

/-- Three physical E conditions at nonzero weights yield the
normalized symmetric triangle table with a nonzero common mixed
entry. The all-zero and all-one coordinates remain arbitrary. -/
theorem caiFuThreeProbe_threeE_triangleNormalForm
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x y z : P.K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstE : CaiFuTernaryFirstE P table x)
    (hmiddleE : CaiFuTernaryMiddleE P table y)
    (hlastE : CaiFuTernaryLastE P table z) :
    ∃ scalar Y Z : P.K,
      scalar ≠ 0 ∧
        table = caiFuThreeProbeTriangleNormalForm
          scalar x y z Y Z := by
  have ht : table ![1, 0, 1] ≠ 0 := by
    intro ht0
    have h001 : table ![0, 0, 1] = 0 := by
      have h := hfirstE.1
      change table ![0, 0, 1] +
        x * table ![1, 0, 1] = 0 at h
      simpa [ht0] using h
    have h100 : table ![1, 0, 0] = 0 := by
      have h := hlastE.2
      change table ![1, 0, 0] +
        z * table ![1, 0, 1] = 0 at h
      simpa [ht0] using h
    have h011 : table ![0, 1, 1] = 0 := by
      have h := hmiddleE.1
      change table ![0, 0, 1] +
        y * table ![0, 1, 1] = 0 at h
      rw [h001] at h
      exact (mul_eq_zero.mp (by simpa using h)).resolve_left hy
    have h110 : table ![1, 1, 0] = 0 := by
      have h := hmiddleE.2
      change table ![1, 0, 0] +
        y * table ![1, 1, 0] = 0 at h
      rw [h100] at h
      exact (mul_eq_zero.mp (by simpa using h)).resolve_left hy
    have h010 : table ![0, 1, 0] = 0 := by
      have h := hfirstE.2
      change table ![0, 1, 0] +
        x * table ![1, 1, 0] = 0 at h
      simpa [h110] using h
    exact hnot
      (caiFuTernary_support_000_111_productType
        P table h001 h010 h011 h100 ht0 h110)
  let scalar : P.K := -(table ![1, 0, 1] / y)
  have hscalar : scalar ≠ 0 := by
    dsimp [scalar]
    exact neg_ne_zero.mpr (div_ne_zero ht hy)
  have htEq : table ![1, 0, 1] = -(scalar * y) := by
    dsimp [scalar]
    field_simp [hy]
  have h001 : table ![0, 0, 1] =
      scalar * x * y := by
    have h := hfirstE.1
    change table ![0, 0, 1] +
      x * table ![1, 0, 1] = 0 at h
    rw [htEq] at h
    linear_combination h
  have h100 : table ![1, 0, 0] =
      scalar * y * z := by
    have h := hlastE.2
    change table ![1, 0, 0] +
      z * table ![1, 0, 1] = 0 at h
    rw [htEq] at h
    linear_combination h
  have h011 : table ![0, 1, 1] =
      -(scalar * x) := by
    have h := hmiddleE.1
    change table ![0, 0, 1] +
      y * table ![0, 1, 1] = 0 at h
    rw [h001] at h
    have hscaled : y *
        (table ![0, 1, 1] + scalar * x) = 0 := by
      linear_combination h
    have hzero :=
      (mul_eq_zero.mp hscaled).resolve_left hy
    linear_combination hzero
  have h110 : table ![1, 1, 0] =
      -(scalar * z) := by
    have h := hmiddleE.2
    change table ![1, 0, 0] +
      y * table ![1, 1, 0] = 0 at h
    rw [h100] at h
    have hscaled : y *
        (table ![1, 1, 0] + scalar * z) = 0 := by
      linear_combination h
    have hzero :=
      (mul_eq_zero.mp hscaled).resolve_left hy
    linear_combination hzero
  have h010 : table ![0, 1, 0] =
      scalar * x * z := by
    have h := hfirstE.2
    change table ![0, 1, 0] +
      x * table ![1, 1, 0] = 0 at h
    rw [h110] at h
    linear_combination h
  let Y : P.K :=
    table ![0, 0, 0] /
      (-(scalar * x * y * z))
  let Z : P.K :=
    table ![1, 1, 1] / scalar
  have hdenomY :
      -(scalar * x * y * z) ≠ 0 := by
    exact neg_ne_zero.mpr
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hscalar hx) hy) hz)
  have h000 : table ![0, 0, 0] =
      -(scalar * x * y * z) * Y := by
    dsimp [Y]
    field_simp [hdenomY]
  have h111 : table ![1, 1, 1] =
      scalar * Z := by
    dsimp [Z]
    field_simp [hscalar]
  refine ⟨scalar, Y, Z, hscalar, ?_⟩
  funext bits
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [caiFuThreeProbeTriangleNormalForm,
      caiFuThreeProbeTriangleSymmetric,
      booleanHammingWeight, Fin.sum_univ_three] <;>
    simp only [h000, h001, h010, h011,
      h100, htEq, h110, h111];
    ring

/-- Cai–Fu Lemma 7.7's `{b,c,d}` triangle branch at the ordered
table level. Three physical E conditions and the two remaining
first-port cube-root determinant probes force a non-product table
to be a nonzero unary tensor multiple of `[-2,1,1,-2]`. -/
theorem caiFuThreeProbe_threeE_twoDets_exceptional
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega x y z : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hnot : ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage table))
    (hfirstE : CaiFuTernaryFirstE P table x)
    (hmiddleE : CaiFuTernaryMiddleE P table y)
    (hlastE : CaiFuTernaryLastE P table z)
    (hdetOne :
      caiFuTernaryFirstDet table (x * omega) = 0)
    (hdetTwo :
      caiFuTernaryFirstDet table (x * omega ^ 2) = 0) :
    ∃ scalar : P.K,
      scalar ≠ 0 ∧
        table = caiFuThreeProbeTriangleNormalForm
          scalar x y z (-2) (-2) := by
  obtain ⟨scalar, Y, Z, hscalar, htable⟩ :=
    caiFuThreeProbe_threeE_triangleNormalForm
      P table x y z hx hy hz hnot
      hfirstE hmiddleE hlastE
  obtain ⟨_, _, hfinal⟩ :=
    caiFuThreeProbe_triangleExceptional_of_twoDets
      P table omega scalar x y z Y Z
      hpoly hscalar hx hy hz htable
      hdetOne hdetTwo hnot
  exact ⟨scalar, hscalar, hfinal⟩

end SymPlGH.Bridge
