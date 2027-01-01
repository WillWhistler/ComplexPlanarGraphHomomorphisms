module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricFirstPowerActual
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPoweredWireFixedCopy

/-!
# Actual bounded-copy symmetric binary seed

The algebraic five-power/cube-root selector is realized by physical
outer-planar boundaries using only the original named right ternary,
the original named right unary, and fixed left equality corollas.
The result is a scaled actual binary outside the four GW 2.11 easy
equations after bounded dressing. The general GW 2.11 hardness
theorem and its encoded planar source remain separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- One original unary label and bounded-copy rows physically realize
the symmetric binary selected by the five-power/cube-root algebra.
The exact projective scale remains explicit. -/
theorem caiFuBoundedCopy_symmetricSeed_actualBinary
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) →
      (P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).K)
    (weight :
      (P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4)).K)
    (hsymmetric : ∀ (permutation : Equiv.Perm (Fin 3))
      (bits : Fin 3 → Fin 2),
      table (bits ∘ permutation) = table bits)
    (hweight : weight ≠ 0)
    (hfourth : weight ^ 4 ≠ 1)
    (hnot : ¬ FixedLanguageProductType
      (P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4))
      (caiFuOneTableLanguage table))
    (hsource : table ∈ actualBoundaryValues
      (caiFuBoundedCopyPalette P.palette.right 4)
      3 (fun _ => false))
    (right : CaiFuNamedRightProjectiveUnary
      (P.withPalette
        (caiFuBoundedCopyPalette P.palette.right 4))
      weight) :
    ∃ binary : (Fin 2 → Fin 2) →
        (P.withPalette
          (caiFuBoundedCopyPalette P.palette.right 4)).K,
      ∃ scalar :
        (P.withPalette
          (caiFuBoundedCopyPalette P.palette.right 4)).K,
      ∃ power : Fin 3,
        scalar ≠ 0 ∧
        (fun bits => scalar * binary bits) ∈
          actualBoundaryValues
            (caiFuBoundedCopyPalette P.palette.right 4)
            2 (fun _ => false) ∧
        binary ![0, 1] = binary ![1, 0] ∧
        ¬ GuoWilliamsBinaryEasyEquations
          (binary ![0, 0])
          (binary ![0, 1] * weight ^ power.val)
          (binary ![1, 1] * weight ^ (2 * power.val)) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  rcases caiFuSymmetricTernary_GWBinaryEscape
      Q table weight hsymmetric hweight hfourth hnot with
    ⟨firstPower, secondPower, hescape⟩ |
    ⟨turns, wireWeight, secondPower, hmenu, hescape⟩
  · let binary : (Fin 2 → Fin 2) → Q.K :=
      caiFuTernaryFirstRawContraction table
      (caiFuPowerUnary 1 weight firstPower)
    let scalar : Q.K := right.scalar ^ firstPower.val
    have hpower := caiFuActualProjectivePower_of_copy
      Q firstPower.val
      (caiFuFivePowerCopyBoundary P.palette.right firstPower)
      right.boundary
      (caiFuFivePowerCopyBoundary_table
        P.palette.right firstPower)
      right.scalar weight right.boundary_table
    have hprobe :
        unaryBoundaryValue
          (fun state : Fin 2 => right.scalar ^ firstPower.val *
            (if state = 0 then 1 else weight ^ firstPower.val)) ∈
        actualBoundaryValues Q.palette 1 ![true] := by
      exact hpower
    have hactual := caiFuSymmetricFirstPower_scaledActual
      Q table weight scalar firstPower.val hsource hprobe
    have hbinary :
        caiFuTernaryFirstRawContraction table
          ![1, weight ^ firstPower.val] = binary := by
      congr 1
      funext state
      fin_cases state <;> simp [caiFuPowerUnary]
    refine ⟨binary, scalar, secondPower,
      pow_ne_zero _ right.scalar_ne_zero, ?_,
      caiFuSymmetricTernary_firstRaw_symmetric Q table hsymmetric
        (caiFuPowerUnary 1 weight firstPower) 0 1, hescape⟩
    rw [hbinary] at hactual
    change (fun bits : Fin 2 → Fin 2 => scalar * binary bits) ∈
      actualBoundaryValues Q.palette 2 (fun _ => false)
    exact hactual
  · obtain ⟨wirePower, hwirePower⟩ :=
      caiFuCubeWeight_eq_smallPower weight wireWeight hmenu
    let binary : (Fin 2 → Fin 2) → Q.K :=
      caiFuThreeProbeWeightedCrossedGram
      (caiFuTernaryCyclicTurns turns table) wireWeight
    let scalar : Q.K := (right.scalar ^ wirePower.val) ^ 2
    obtain ⟨gadget, hplane, ⟨cert, hword⟩, heval⟩ :=
      (mem_actualBoundaryValues_iff Q.palette 3
        (fun _ : Fin 3 => false) table).mp hsource
    let source : PaletteFormalBoundary Q.palette
        (fun _ : Fin 3 => false) :=
      ⟨gadget, hplane, cert, hword⟩
    have htable : source.sourceValue = table := heval
    have hactual := caiFuPoweredWeightedCrossedGram_scaledActual
      Q wirePower.val source
      (caiFuPoweredWireCopyBoundary
        P.palette.right wirePower)
      right.boundary
      (caiFuPoweredWireCopyBoundary_table
        P.palette.right wirePower)
      right.scalar weight right.boundary_table
    have hturn := caiFuTernaryCyclicTurns_eq_of_symmetric
      Q table hsymmetric turns
    refine ⟨binary, scalar, secondPower,
      pow_ne_zero _ (pow_ne_zero _ right.scalar_ne_zero), ?_,
      caiFuThreeProbeWeightedCrossedGram_symmetric
        (caiFuTernaryCyclicTurns turns table) wireWeight 0 1,
      hescape⟩
    have heq :
        (fun bits : Fin 2 → Fin 2 =>
          (right.scalar ^ wirePower.val) ^ 2 *
            caiFuThreeProbeWeightedCrossedGram
              source.sourceValue (weight ^ wirePower.val) bits) =
        (fun bits : Fin 2 → Fin 2 => scalar * binary bits) := by
      funext bits
      simp [binary, scalar, htable, hwirePower, hturn]
    rw [heq] at hactual
    exact hactual

end SymPlGH.Bridge
