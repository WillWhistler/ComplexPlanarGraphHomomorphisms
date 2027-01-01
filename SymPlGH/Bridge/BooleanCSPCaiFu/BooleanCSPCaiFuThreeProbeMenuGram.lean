module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeTwoCopyGram

/-!
# The cube-root unary menu and the asymmetric two-copy gadget

The three available normalized unaries are `[1,x]`, `[1,y]`,
and `[1,z]`. Multiplying these at the three ports of the
first-bit-flipped triangle does not erase every unary factor:
three parity signs remain. On two crossed copies, the two
internal signs cancel, and the external signs change the Gram
matrix's off-diagonal entries from -2 to 2. Both matrices are
non-product. This exact law keeps the published unary resource
assumptions visible.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

/-- Pointwise multiplication by three normalized unary probes. -/
def caiFuThreeProbeMenuCorrected
    {K : Type} [Field K]
    (table : (Fin 3 → Fin 2) → K)
    (x y z : K)
    (bits : Fin 3 → Fin 2) : K :=
  table bits *
    (if bits 0 = 0 then 1 else x) *
    (if bits 1 = 0 then 1 else y) *
    (if bits 2 = 0 then 1 else z)

/-- Available cube-menu unaries leave one parity sign at each
port of the flipped exceptional triangle. -/
theorem caiFuThreeProbeMenuCorrected_flippedNormalForm
    (P : Presentation 2)
    (scalar x y z : P.K)
    (hx : x ≠ 0)
    (bits : Fin 3 → Fin 2) :
    caiFuThreeProbeMenuCorrected
        (caiFuTernaryFlipFirst
          (caiFuThreeProbeTriangleNormalForm
            scalar x⁻¹ y z (-2) (-2)))
        x y z bits =
      (scalar * y * z) *
        (if bits 0 = 0 then 1 else -1) *
        (if bits 1 = 0 then -1 else 1) *
        (if bits 2 = 0 then -1 else 1) *
        caiFuThreeProbeFlippedExceptional bits := by
  have hbits : bits = ![bits 0, bits 1, bits 2] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  generalize hb2 : bits 2 = b2
  fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [caiFuThreeProbeMenuCorrected,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip,
      caiFuThreeProbeTriangleNormalForm,
      caiFuThreeProbeFlippedExceptional,
      caiFuThreeProbeTriangleSymmetric,
      booleanHammingWeight,
      Fin.sum_univ_three] <;>
    field_simp [hx] <;> simp

/-- Two copies of the menu-corrected asymmetric triangle give a
nonzero scalar multiple of `[7,2,7]`. -/
theorem caiFuThreeProbeMenuCorrected_crossedGram
    (P : Presentation 2)
    (scalar x y z : P.K)
    (hx : x ≠ 0)
    (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (caiFuThreeProbeMenuCorrected
          (caiFuTernaryFlipFirst
            (caiFuThreeProbeTriangleNormalForm
              scalar x⁻¹ y z (-2) (-2)))
          x y z) bits =
      (scalar * y * z) ^ 2 *
        (if bits 0 = bits 1 then 7 else 2) := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuThreeProbeCrossedGram,
      caiFuThreeProbeMenuCorrected_flippedNormalForm P
        scalar x y z hx,
      caiFuThreeProbeFlippedExceptional,
      caiFuTernaryFlipFirst,
      caiFuTernaryFlipFirstAssignment_vec,
      caiFuBitFlip,
      caiFuThreeProbeTriangleSymmetric,
      booleanHammingWeight,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- The menu-corrected crossed binary remains outside the official
product-type class whenever the original triangle scale and all
three menu weights are nonzero. -/
theorem caiFuThreeProbeMenuCorrected_crossedGram_nonproduct
    (P : Presentation 2)
    (scalar x y z : P.K)
    (hscalar : scalar ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuTernaryFlipFirst
              (caiFuThreeProbeTriangleNormalForm
                scalar x⁻¹ y z (-2) (-2)))
            x y z))) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  let binary : (Fin 2 → Fin 2) → P.K :=
    fun bits => if bits 0 = bits 1 then 7 else 2
  have hbinary :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage binary) := by
    intro hproduct
    have hcriterion :=
      (caiFuBinaryOneTable_productType_iff_entrywise
        P binary).mp hproduct
    rcases hcriterion with hdet | hdiag | hanti
    · norm_num [binary] at hdet
    · norm_num [binary] at hdiag
    · norm_num [binary] at hanti
  have hscale : (scalar * y * z) ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (mul_ne_zero (mul_ne_zero hscalar hy) hz)
  have htable :
      caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuTernaryFlipFirst
              (caiFuThreeProbeTriangleNormalForm
                scalar x⁻¹ y z (-2) (-2)))
            x y z) =
        (fun bits => (scalar * y * z) ^ 2 * binary bits) := by
    funext bits
    exact caiFuThreeProbeMenuCorrected_crossedGram
      P scalar x y z hx bits
  rw [htable, caiFuOneTableProductType_scale_iff
    P binary ((scalar * y * z) ^ 2) hscale]
  exact hbinary

end SymPlGH.Bridge
