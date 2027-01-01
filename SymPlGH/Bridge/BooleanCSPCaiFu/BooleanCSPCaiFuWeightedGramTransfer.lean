module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWeightedTwoCopyPhysical
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThreeProbeAllGram

/-!
# Transfer from fully corrected Gram to physical weighted wires

The physical gadget corrects only its four internal source ports.
The two external unary factors in the semantic Gram remain as
pointwise factors on the binary boundary. Multiplying a binary
table by these unary factors preserves official product type, so
a non-product fully corrected Gram forces the physically weighted
Gram to be non-product as well.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- A normalized unary factor on each of the two external ports. -/
def caiFuBinaryExternalMenuScale
    {K : Type} [Field K]
    (binary : (Fin 2 → Fin 2) → K)
    (weight : K)
    (bits : Fin 2 → Fin 2) : K :=
  binary bits *
    (if bits 0 = 0 then 1 else weight) *
    (if bits 1 = 0 then 1 else weight)

/-- Official binary product type is closed under the same unary
factor on both external ports, including a zero unary weight. -/
theorem caiFuBinaryExternalMenuScale_productType
    (P : Presentation 2)
    (binary : (Fin 2 → Fin 2) → P.K)
    (weight : P.K)
    (hproduct : FixedLanguageProductType P
      (caiFuOneTableLanguage binary)) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuBinaryExternalMenuScale binary weight)) := by
  have h00 :
      caiFuBinaryExternalMenuScale binary weight ![0, 0] =
        binary ![0, 0] := by
    simp [caiFuBinaryExternalMenuScale]
  have h01 :
      caiFuBinaryExternalMenuScale binary weight ![0, 1] =
        binary ![0, 1] * weight := by
    simp [caiFuBinaryExternalMenuScale]
  have h10 :
      caiFuBinaryExternalMenuScale binary weight ![1, 0] =
        binary ![1, 0] * weight := by
    simp [caiFuBinaryExternalMenuScale]
  have h11 :
      caiFuBinaryExternalMenuScale binary weight ![1, 1] =
        binary ![1, 1] * weight ^ 2 := by
    simp [caiFuBinaryExternalMenuScale]
    ring
  rcases (caiFuBinaryOneTable_productType_iff_entrywise
      P binary).mp hproduct with hdet | hdiag | hanti
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryExternalMenuScale binary weight)).mpr
    left
    rw [h00, h01, h10, h11]
    calc
      binary ![0, 0] *
          (binary ![1, 1] * weight ^ 2) =
          (binary ![0, 0] * binary ![1, 1]) *
            weight ^ 2 := by ring
      _ = (binary ![0, 1] * binary ![1, 0]) *
            weight ^ 2 := by rw [hdet]
      _ = (binary ![0, 1] * weight) *
            (binary ![1, 0] * weight) := by ring
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryExternalMenuScale binary weight)).mpr
    right
    left
    rw [h01, h10]
    exact ⟨by rw [hdiag.1]; ring,
      by rw [hdiag.2]; ring⟩
  · apply (caiFuBinaryOneTable_productType_iff_entrywise
      P (caiFuBinaryExternalMenuScale binary weight)).mpr
    right
    right
    rw [h00, h11]
    exact ⟨hanti.1, by rw [hanti.2]; ring⟩

/-- Correcting all six ternary ports with `[1,x]`, `[1,y]`,
`[1,z]` differs from the physical two-weighted-wire network only
by the two external `[1,x]` factors. The internal wire weight is
the product `y z`, because the crossed seam pairs one `y` and one
`z` source port. -/
theorem caiFuThreeProbeMenuGram_eq_externalWeightedGram
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x y z : P.K)
    (bits : Fin 2 → Fin 2) :
    caiFuThreeProbeCrossedGram
        (caiFuThreeProbeMenuCorrected table x y z) bits =
      caiFuBinaryExternalMenuScale
        (caiFuThreeProbeWeightedCrossedGram
          table (y * z)) x bits := by
  have hbits : bits = ![bits 0, bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  generalize hb0 : bits 0 = b0
  generalize hb1 : bits 1 = b1
  fin_cases b0 <;> fin_cases b1 <;>
    simp [caiFuThreeProbeCrossedGram,
      caiFuThreeProbeMenuCorrected,
      caiFuBinaryExternalMenuScale,
      caiFuThreeProbeWeightedCrossedGram,
      Fin.sum_univ_two] <;>
    ring

/-- Non-product type of the fully corrected Gram transfers to the
physically realized weighted-wire Gram. -/
theorem caiFuThreeProbeWeightedGram_nonproduct
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (x y z : P.K)
    (hfull :
      ¬ FixedLanguageProductType P
        (caiFuOneTableLanguage
          (caiFuThreeProbeCrossedGram
            (caiFuThreeProbeMenuCorrected
              table x y z)))) :
    ¬ FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuThreeProbeWeightedCrossedGram
          table (y * z))) := by
  intro hweighted
  have hscaled := caiFuBinaryExternalMenuScale_productType
    P (caiFuThreeProbeWeightedCrossedGram
      table (y * z)) x hweighted
  have htable :
      caiFuThreeProbeCrossedGram
          (caiFuThreeProbeMenuCorrected
            table x y z) =
        caiFuBinaryExternalMenuScale
          (caiFuThreeProbeWeightedCrossedGram
            table (y * z)) x := by
    funext bits
    exact caiFuThreeProbeMenuGram_eq_externalWeightedGram
      P table x y z bits
  rw [htable] at hfull
  exact hfull hscaled

/-- The published three-weight cube-root menu is closed under
multiplication, including its trivial weight. -/
theorem caiFuCubeWeight_mul
    {K : Type} [Field K]
    (omega x y : K)
    (hpoly : omega ^ 2 + omega + 1 = 0)
    (hx : CaiFuCubeWeight omega x)
    (hy : CaiFuCubeWeight omega y) :
    CaiFuCubeWeight omega (x * y) := by
  have hthree := caiFuCubeRoot_pow_three omega hpoly
  have hfour : omega ^ 4 = omega := by
    calc
      omega ^ 4 = omega ^ 3 * omega := by ring
      _ = omega := by rw [hthree]; ring
  rcases hx with hx | hx | hx <;>
    rcases hy with hy | hy | hy <;>
    rw [hx, hy]
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inl (by calc
      omega * omega ^ 2 = omega ^ 3 := by ring
      _ = 1 := hthree)
  · exact Or.inr (Or.inr (by ring))
  · exact Or.inl (by calc
      omega ^ 2 * omega = omega ^ 3 := by ring
      _ = 1 := hthree)
  · exact Or.inr (Or.inl (by calc
      omega ^ 2 * omega ^ 2 = omega ^ 4 := by ring
      _ = omega := hfour))

/-- The nine cube probes select a physical wire weight in the
same finite menu and a non-product weighted crossed Gram table. -/
theorem caiFuThreeProbe_cubeCor78_weightedBinary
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
        CaiFuCubeWeight omega (y * z) ∧
        ¬ FixedLanguageProductType P
          (caiFuOneTableLanguage
            (caiFuThreeProbeWeightedCrossedGram
              (caiFuTernaryCyclicTurns turns table)
              (y * z))) := by
  obtain ⟨turns, x, y, z, hx, hy, hz, hfull⟩ :=
    caiFuThreeProbe_cubeCor78_semanticBinary
      P table omega H
  exact ⟨turns, x, y, z,
    hx, hy, hz,
    caiFuCubeWeight_mul omega y z H.cube hy hz,
    caiFuThreeProbeWeightedGram_nonproduct
      P (caiFuTernaryCyclicTurns turns table)
      x y z hfull⟩

end SymPlGH.Bridge
