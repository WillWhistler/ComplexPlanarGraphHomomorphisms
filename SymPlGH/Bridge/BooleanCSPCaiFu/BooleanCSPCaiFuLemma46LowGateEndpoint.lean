module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenLeftGateMinimum
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma46LowGateQuaternary

/-!
# The actual nonaffine diagonal in Cai–Fu Lemma 4.6

Minimum-arity descent and both full even charts give the same
original-field diagonal resource for sources of either parity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- A nonaffine actual parity source and the sign and paired-one
resources give an actual nonaffine diagonal with the low named
left gates and a unit right equality. -/
theorem caiFuActualParityLeftGates_exists_diagonal
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (wire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (wireValue : ∀ x y : Fin 2, wire.sourceValue ![x,y] = if x = y then 1 else 0)
    (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (signScale : P.K) (signScaleNZ : signScale ≠ 0)
    (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
      if x = y then (if x = 0 then signScale else -signScale) else 0)
    (pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (pairScale : P.K) (pairScaleNZ : pairScale ≠ 0)
    (pairValue : pairedOne.sourceValue (fun _ => 1) = pairScale)
    (onlyOne : ∀ word, pairedOne.sourceValue word ≠ 0 → word = fun _ => 1)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false)) (scale ratio : P.K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ ratio ^ 4 ≠ 1 ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0 := by
  rcases caiFuActualParityLeftGates_diagonal_or_smallChart P pin binary ternary wire wireValue
    sign signScale signScaleNZ signValue pairedOne pairScale pairScaleNZ pairValue onlyOne
    m source parityClass supported outside with result | ⟨input, full⟩
  · exact result
  · rcases input with ⟨n, positive, row, vacuum, roots, even, bad, affineSupport, chart,
      dimension, nonconstant, sections⟩
    change chart.dimension + 1 = n + 2 at full
    rcases dimension with two | three
    · have nThree : n = 1 := by omega
      subst n
      exact caiFuActualEvenTernary_diagonal_of_twoFree P row chart two roots even bad
        pin binary ternary wire wireValue
    · have nFour : n = 2 := by omega
      subst n
      exact caiFuActualEvenQuaternary_diagonal_of_threeFree P row chart three roots even sections bad
        pin binary wire wireValue

end SymPlGH.Bridge
