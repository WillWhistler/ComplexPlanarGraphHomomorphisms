module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateOddNormalizationEQcTwo

/-!
# Theorem 5.2 source reduction from either parity

The nonzero-vacuum four-port descent needs only named left `EQᶜ₁`
and `EQᶜ₂`. The normalization before it uses the named left
`EQᶜ₃` as well as a supplied actual unit right equality. This
theorem retains that right-shore premise explicitly and requires
no actual left EQ₄.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

private theorem emptyWord (m : ℕ) :
    binaryWordOfSupport (∅ : Finset (Fin m)) = (fun _ => 0) := by
  funext i
  simp [binaryWordOfSupport]

/-- An ordered nonmatchgate table of either parity yields an actual
four-port even nonmatchgate table over the same palette. The only
additional right-shore resource is a unit equality boundary. -/
theorem caiFuActualFourNonmatchgate_of_namedEQcTwo_anyParity
    (pin : CaiFuZeroPinResource palette)
    (binary : CaiFuEvenParityGateResource palette 1)
    (ternary : CaiFuEvenParityGateResource palette 2)
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hright : ∀ u v : Fin 2, rightEq.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (n : ℕ) (hn : 2 ≤ n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (parity : CaiFuCoefficientEvenParity
        (caiFuActualMatchgateCoefficients source) ∨
      (∀ bits, source.sourceValue bits ≠ 0 →
        booleanHammingWeight bits % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients source)) :
    ∃ actual : PaletteFormalBoundary palette
        (fun _ : Fin 4 => false),
      CaiFuCoefficientEvenParity
        (caiFuActualMatchgateCoefficients actual) ∧
      caiFuActualMatchgateCoefficients actual ∅ ≠ 0 ∧
      ¬ CaiFuMatchgateIdentities
        (caiFuActualMatchgateCoefficients actual) := by
  have nonzero : ∃ bits, source.sourceValue bits ≠ 0 := by
    by_contra! allZero
    apply outside
    intro a b
    simp [caiFuActualMatchgateCoefficients, allZero]
  have hfour : 4 ≤ n + 2 := by omega
  rcases parity with even | odd
  · have vacuum (h : caiFuActualMatchgateCoefficients source ∅ = 0) :
        source.sourceValue (fun _ => 0) = 0 := by
      change source.sourceValue (binaryWordOfSupport ∅) = 0 at h
      rwa [emptyWord] at h
    by_cases hzero : caiFuActualMatchgateCoefficients source ∅ = 0
    · obtain ⟨_, _, ready, _, _, _, hreadyVacuum,
        hreadyEven, hreadyOutside⟩ :=
        caiFuActualEvenMatchgate_normalize_of_namedEQcTwo
          pin binary ternary rightEq hright n (by omega)
          source nonzero (vacuum hzero) even outside
      exact caiFuActualFourNonmatchgate_of_namedEQcTwo
        pin binary (n + 2) hfour ready hreadyEven
        (by change ready.sourceValue (binaryWordOfSupport ∅) ≠ 0
            rw [emptyWord]
            exact hreadyVacuum)
        hreadyOutside
    · exact caiFuActualFourNonmatchgate_of_namedEQcTwo
        pin binary (n + 2) hfour source even hzero outside
  · obtain ⟨ready, hreadyEven, hreadyVacuum, hreadyOutside⟩ :=
      caiFuActualOddMatchgate_normalize_of_namedEQcTwo
        pin binary ternary rightEq hright n (by omega)
        source nonzero odd outside
    exact caiFuActualFourNonmatchgate_of_namedEQcTwo
      pin binary (n + 2) hfour ready hreadyEven
      hreadyVacuum hreadyOutside

end SymPlGH.Bridge
