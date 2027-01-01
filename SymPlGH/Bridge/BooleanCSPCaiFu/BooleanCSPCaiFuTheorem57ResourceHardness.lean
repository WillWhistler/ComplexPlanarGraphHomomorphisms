module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem55
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SignAndPaired

/-!
# The checked hard terminals of Cai–Fu Theorem 5.7

The nonaffine diagonal, sign-and-paired-one and scaled right EQ₄
alternatives give structured hardness. The remaining physical output
is a nonzero scaled crossover on the original palette.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- A normalized actual even four-port nonmatchgate and a parity
nonaffine source give hardness or a literal scaled crossover. -/
theorem caiFuTheorem57_normalizedFour_structuredHardOrCrossing
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outsideMatchgate : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (m : ℕ) (nonaffine : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → nonaffine.sourceValue word = 0)
    (outsideAffine : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P nonaffine)) :
    CaiFuStructuredPlanarHard P ∨
      ∃ (crossing : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false)) (scale : P.K),
        scale ≠ 0 ∧ ∀ word, crossing.sourceValue word =
          scale * (if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0) := by
  cases caiFuTheorem57Resources_of_normalizedFour P pin binary ternary source even vacuum outsideMatchgate with
  | diagonal cap scale ratio scaleNZ ratioNZ notRoot read =>
    exact Or.inl (caiFuTheorem55_structuredHard P pin binary ternary cap scale ratio scaleNZ ratioNZ
      notRoot read 4 source (Or.inl even) outsideMatchgate)
  | signAndPairedOne sign pairedOne signScale pairScale signNZ pairNZ signValue pairValue =>
    obtain ⟨cleared⟩ := caiFuTheorem57_signAndPairedOne_paidClearedSource P pin binary ternary sign pairedOne
      signScale pairScale signNZ pairNZ signValue pairValue m nonaffine parityClass supported outsideAffine
      2 (by decide) source (Or.inl even) outsideMatchgate
    exact Or.inl cleared.structured_hard
  | crossover crossing scale scaleNZ read => exact Or.inr ⟨crossing, scale, scaleNZ, read⟩
  | copyFour copy scale scaleNZ read =>
    have wireValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
      simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
    exact Or.inl (caiFuParity_structuredHard_of_scaledRightCopyFour P copy pin.boundary binary.boundary
      ternary.boundary scale scaleNZ read pin.boundary_table wireValue ternary.actual_ternary_table
      m nonaffine parityClass supported outsideAffine)

end SymPlGH.Bridge
