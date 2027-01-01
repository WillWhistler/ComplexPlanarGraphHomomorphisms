module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeCubeClassification
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeMenuGram

/-!
# The connected cube-root exceptional two-copy binary

The available normalized unary menu cancels the three unary
factors of the connected Lemma 7.7 form. The crossed two-copy
contraction then has an explicit non-product binary table. This
is the algebraic part of Cai–Fu Corollary 7.8 for the connected
case; physical unary insertion is a separate reduction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

/-- The exceptional root `xi = rho²` also satisfies the same
nontrivial cube-root polynomial as the published `omega`. -/
theorem caiFuThreeProbe_rootParameter_poly
    {K : Type} [Field K]
    (omega rho xi : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hrho : rho = omega ∨ rho = omega ^ 2)
    (hxi : xi = rho ^ 2) :
    xi ^ 2 + xi + 1 = 0 := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  have hfour : omega ^ 4 = omega := by
    calc
      omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  rcases hrho with hρ | hρ
  · rw [hρ] at hxi
    rw [hxi]
    calc
      (omega ^ 2) ^ 2 + omega ^ 2 + 1 =
          omega ^ 4 + omega ^ 2 + 1 := by ring
      _ = omega ^ 2 + omega + 1 := by rw [hfour]; ring
      _ = 0 := hpoly
  · rw [hρ] at hxi
    rw [hxi]
    calc
      ((omega ^ 2) ^ 2) ^ 2 +
          (omega ^ 2) ^ 2 + 1 =
          omega ^ 2 + omega + 1 := by
            rw [show (omega ^ 2) ^ 2 = omega from by
              calc
                (omega ^ 2) ^ 2 = omega ^ 4 := by ring
                _ = omega := hfour]
      _ = 0 := hpoly

/-- The four entries of the two-copy crossed Gram table of
`[1,-1,xi,-xi]`, before using the root equation. -/
theorem caiFuThreeProbeRootExceptional_crossedGram
    (P : Presentation 2)
    (xi : P.K)
    (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (caiFuThreeProbeRootExceptional xi) bits =
      if bits 0 = 0 then
        (if bits 1 = 0 then 3 + xi ^ 2
         else -(1 + 2 * xi + xi ^ 2))
      else
        (if bits 1 = 0 then -(1 + 2 * xi + xi ^ 2)
         else 1 + 3 * xi ^ 2) := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuThreeProbeCrossedGram,
      caiFuThreeProbeRootExceptional,
      booleanHammingWeight,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- For a nontrivial cube root, the two-copy Gram entries simplify
to diagonal `3+xi²`, `1+3xi²` and off-diagonal `-xi`. -/
theorem caiFuThreeProbeRootExceptional_crossedGram_root
    (P : Presentation 2)
    (xi : P.K)
    (hpoly : xi ^ 2 + xi + 1 = 0)
    (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (caiFuThreeProbeRootExceptional xi) bits =
      if bits 0 = 0 then
        (if bits 1 = 0 then 3 + xi ^ 2 else -xi)
      else
        (if bits 1 = 0 then -xi else 1 + 3 * xi ^ 2) := by
  rw [caiFuThreeProbeRootExceptional_crossedGram]
  have hoff : -(1 + 2 * xi + xi ^ 2) = -xi := by
    linear_combination -hpoly
  split_ifs <;> simp [hoff]

/-- The connected root-exceptional Gram binary is outside the
official product-type class. Its determinant is `6 xi²`. -/
theorem caiFuThreeProbeRootExceptional_crossedGram_nonproduct
    (P : Presentation 2)
    (xi : P.K)
    (hpoly : xi ^ 2 + xi + 1 = 0) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeCrossedGram
          (caiFuThreeProbeRootExceptional xi))) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  have hxi0 : xi ≠ 0 := caiFuCubeRoot_ne_zero xi hpoly
  have hthree := caiFuCubeRoot_pow_three xi hpoly
  have hfour : xi ^ 4 = xi := by
    calc
      xi ^ 4 = xi ^ 3 * xi := by ring
      _ = xi := by rw [hthree]; ring
  have hdet :
      (3 + xi ^ 2) * (1 + 3 * xi ^ 2) -
          (-xi) * (-xi) = 6 * xi ^ 2 := by
    calc
      (3 + xi ^ 2) * (1 + 3 * xi ^ 2) -
          (-xi) * (-xi) =
          3 * (xi ^ 4 - xi) +
          3 * (xi ^ 2 + xi + 1) +
          6 * xi ^ 2 := by ring
      _ = 6 * xi ^ 2 := by rw [hfour, hpoly]; ring
  have hdetNe :
      (3 + xi ^ 2) * (1 + 3 * xi ^ 2) ≠
        (-xi) * (-xi) := by
    intro h
    have hzero : (6 : P.K) * xi ^ 2 = 0 := by
      rw [h] at hdet
      simpa using hdet.symm
    have hnonzero : (6 : P.K) * xi ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hxi0)
    exact hnonzero hzero
  have hdiag : (3 : P.K) + xi ^ 2 ≠ 0 := by
    intro h
    have hxi : xi = 2 := by
      linear_combination hpoly - h
    norm_num [hxi] at hpoly
  let binary := caiFuThreeProbeCrossedGram
    (caiFuThreeProbeRootExceptional xi)
  have h00 : binary ![0, 0] = 3 + xi ^ 2 := by
    simpa [binary] using
      caiFuThreeProbeRootExceptional_crossedGram_root
        P xi hpoly ![0, 0]
  have h01 : binary ![0, 1] = -xi := by
    simpa [binary] using
      caiFuThreeProbeRootExceptional_crossedGram_root
        P xi hpoly ![0, 1]
  have h10 : binary ![1, 0] = -xi := by
    simpa [binary] using
      caiFuThreeProbeRootExceptional_crossedGram_root
        P xi hpoly ![1, 0]
  have h11 : binary ![1, 1] = 1 + 3 * xi ^ 2 := by
    simpa [binary] using
      caiFuThreeProbeRootExceptional_crossedGram_root
        P xi hpoly ![1, 1]
  intro hproduct
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P binary).mp hproduct with hproduct | hproduct | hproduct
  · rw [h00, h01, h10, h11] at hproduct
    exact hdetNe hproduct
  · exact (neg_ne_zero.mpr hxi0) (h01.symm.trans hproduct.1)
  · exact hdiag (h00.symm.trans hproduct.1)

/-- The available `[1,x]`, `[1,y]`, `[1,z]` probes cancel the
three unary factors in the connected root form. -/
theorem caiFuThreeProbeMenuCorrected_rootNormalForm
    (P : Presentation 2)
    (scalar xi x y z : P.K)
    (bits : Fin 3 → Fin 2) :
    caiFuThreeProbeMenuCorrected
        (caiFuThreeProbeRootNormalForm scalar xi x y z)
        x y z bits =
      (scalar * x * y * z) *
        caiFuThreeProbeRootExceptional xi bits := by
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [caiFuThreeProbeMenuCorrected,
      caiFuThreeProbeRootNormalForm] <;>
    ring

/-- The connected normal form gives a non-product two-copy binary
after the three available normalized unary probes. -/
theorem caiFuThreeProbeMenuCorrected_rootGram_nonproduct
    (P : Presentation 2)
    (omega rho scalar x y z : P.K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hrho : rho = omega ∨ rho = omega ^ 2)
    (hscalar : scalar ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuThreeProbeRootNormalForm
              scalar (rho ^ 2) x y z)
            x y z))) := by
  have hxiPoly := caiFuThreeProbe_rootParameter_poly
    omega rho (rho ^ 2) hpoly hrho rfl
  have hscale : scalar * x * y * z ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero hscalar hx) hy) hz
  have htable :
      caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuThreeProbeRootNormalForm
              scalar (rho ^ 2) x y z)
            x y z) =
        (fun bits => (scalar * x * y * z) ^ 2 *
          caiFuThreeProbeCrossedGram
            (caiFuThreeProbeRootExceptional (rho ^ 2)) bits) := by
    funext bits
    simp only [caiFuThreeProbeCrossedGram,
      caiFuThreeProbeMenuCorrected_rootNormalForm]
    exact caiFuThreeProbeCrossedGram_scale
      P (caiFuThreeProbeRootExceptional (rho ^ 2))
        (scalar * x * y * z) bits
  rw [htable, caiFuOneTableProductType_scale_iff
    P _ _ (pow_ne_zero 2 hscale)]
  exact caiFuThreeProbeRootExceptional_crossedGram_nonproduct
    P (rho ^ 2) hxiPoly

end SymPlGH.Bridge
