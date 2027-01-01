module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeRootGram

/-!
# Uniform semantic two-copy outcome of Cai–Fu Corollary 7.8

The connected and both triangle branches of the nine-probe
classification all yield a non-product binary after available
cube-menu unary corrections and a crossed two-copy contraction.
The exceptional asymmetric branch records its physical cyclic
turn explicitly. This is a table-level theorem; encoded planar
unary insertion and gadget substitution remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core.CaiFu
open scoped Classical BigOperators

/-- The menu-corrected symmetric `[-2,1,1,-2]` triangle has
crossed Gram table `[7,2,7]`, up to the exact squared scale. -/
theorem caiFuThreeProbeMenuCorrected_symmetricCrossedGram
    (P : Presentation 2)
    (scalar x y z : P.K)
    (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (caiFuThreeProbeMenuCorrected
          (caiFuThreeProbeTriangleNormalForm
            scalar x y z (-2) (-2))
          x y z) bits =
      (scalar * x * y * z) ^ 2 *
        (if bits 0 = bits 1 then 7 else 2) := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuThreeProbeCrossedGram,
      caiFuThreeProbeMenuCorrected,
      caiFuThreeProbeTriangleNormalForm,
      caiFuThreeProbeTriangleSymmetric,
      booleanHammingWeight,
      Fin.sum_univ_two, Fin.sum_univ_three] <;>
    ring

/-- The symmetric triangle's menu-corrected crossed binary is
officially non-product whenever its scale and menu probes are
nonzero. -/
theorem caiFuThreeProbeMenuCorrected_symmetricGram_nonproduct
    (P : Presentation 2)
    (scalar x y z : P.K)
    (hscalar : scalar ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuThreeProbeTriangleNormalForm
              scalar x y z (-2) (-2))
            x y z))) := by
  letI : CharZero P.K := algebraRat.charZero P.K
  let binary : (Fin 2 → Fin 2) → P.K :=
    fun bits => if bits 0 = bits 1 then 7 else 2
  have hbinary :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage binary) := by
    intro hproduct
    rcases (caiFuBinaryOneTable_productType_iff_entrywise
        P binary).mp hproduct with hdet | hdiag | hanti
    · norm_num [binary] at hdet
    · norm_num [binary] at hdiag
    · norm_num [binary] at hanti
  have hscale : (scalar * x * y * z) ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero hscalar hx) hy) hz)
  have htable :
      caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            (caiFuThreeProbeTriangleNormalForm
              scalar x y z (-2) (-2))
            x y z) =
        (fun bits => (scalar * x * y * z) ^ 2 *
          binary bits) := by
    funext bits
    exact caiFuThreeProbeMenuCorrected_symmetricCrossedGram
      P scalar x y z bits
  rw [htable, caiFuOneTableProductType_scale_iff
    P binary ((scalar * x * y * z) ^ 2) hscale]
  exact hbinary

/-- All nine product-type cube probes of a non-product ternary
force a non-product binary through one of the two-copy algebraic
gadgets. The chosen unary probes are members of the published
menu, and `turns` is an actual cyclic port order. -/
theorem caiFuThreeProbe_cubeCor78_semanticBinary
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (omega : P.K)
    (H : CaiFuThreeProbeCubeHypotheses P table omega
      (caiFuThreeCubeWeightAt omega)) :
    ∃ turns : Fin 3,
      ∃ x y z : P.K,
        CaiFuCubeWeight omega x ∧
        CaiFuCubeWeight omega y ∧
        CaiFuCubeWeight omega z ∧
        ¬ FixedLanguageProductType P
          (caiFuOneTableLanguage
            (caiFuThreeProbeCrossedGram
              (caiFuThreeProbeMenuCorrected
                (caiFuTernaryCyclicTurns turns table)
                x y z))) := by
  rcases caiFuThreeProbe_cubeLemma77_classification
      P table omega H with
    ⟨xi, rho, scalar, x, y, z, _hxi,
      hxiRoot, hrho, hscalar, hx, hy, hz,
      htable⟩ |
    ⟨scalar, x, y, z, hscalar,
      hx, hy, hz, htable⟩ |
    ⟨turns, scalar, x, y, z, hscalar,
      hx, hy, hz, htable⟩
  · refine ⟨0, x, y, z, hx, hy, hz, ?_⟩
    have hx0 := caiFuCubeWeight_ne_zero omega x H.cube hx
    have hy0 := caiFuCubeWeight_ne_zero omega y H.cube hy
    have hz0 := caiFuCubeWeight_ne_zero omega z H.cube hz
    simp only [caiFuTernaryCyclicTurns,
      htable, hxiRoot]
    exact caiFuThreeProbeMenuCorrected_rootGram_nonproduct
      P omega rho scalar x y z
      H.cube hrho hscalar hx0 hy0 hz0
  · refine ⟨0, x, y, z, hx, hy, hz, ?_⟩
    have hx0 := caiFuCubeWeight_ne_zero omega x H.cube hx
    have hy0 := caiFuCubeWeight_ne_zero omega y H.cube hy
    have hz0 := caiFuCubeWeight_ne_zero omega z H.cube hz
    simp only [caiFuTernaryCyclicTurns,
      htable]
    exact caiFuThreeProbeMenuCorrected_symmetricGram_nonproduct
      P scalar x y z hscalar hx0 hy0 hz0
  · refine ⟨turns, x, y, z, hx, hy, hz, ?_⟩
    have hx0 := caiFuCubeWeight_ne_zero omega x H.cube hx
    have hy0 := caiFuCubeWeight_ne_zero omega y H.cube hy
    have hz0 := caiFuCubeWeight_ne_zero omega z H.cube hz
    rw [htable]
    exact caiFuThreeProbeMenuCorrected_crossedGram_nonproduct
      P scalar x y z hscalar hx0 hy0 hz0

end SymPlGH.Bridge
