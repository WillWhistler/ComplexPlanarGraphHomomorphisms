module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateAnyParityFour

/-!
# Physical two-zero-cap readout of a four-port pair coefficient

Two ordered actual zero caps delete the complementary ports of an
even four-port boundary. The two surviving ports stay increasing,
including the three nonadjacent pairs. Their binary table records the
original vacuum and selected pair coefficient with unit pin scale.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Two literal source-ordered zero caps, with the second cap indexed
after the first port has been removed. -/
def caiFuActualFourPairReadout
    (pin : CaiFuZeroPinResource palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (first : Fin 4) (second : Fin 3) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualOrderedZeroPin 1
    (caiFuActualOrderedZeroPin 2 source pin first) pin second

/-- Full occupied-set readout after both physical pins. -/
theorem caiFuActualFourPairReadout_coefficients
    (pin : CaiFuZeroPinResource palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (first : Fin 4) (second : Fin 3)
    (support : Finset (Fin 2)) :
    caiFuActualMatchgateCoefficients
        (caiFuActualFourPairReadout pin source first second) support =
      caiFuActualMatchgateCoefficients source
        ((support.map second.succAboveOrderEmb.toEmbedding).map
          first.succAboveOrderEmb.toEmbedding) := by
  unfold caiFuActualFourPairReadout
  rw [caiFuActualOrderedZeroPin_coefficients,
    caiFuActualOrderedZeroPin_coefficients]
  rfl

/-- The two remaining ordered positions are exactly these two
original positions. -/
theorem caiFuActualFourPairReadout_pair
    (pin : CaiFuZeroPinResource palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (first : Fin 4) (second : Fin 3) :
    caiFuActualMatchgateCoefficients
        (caiFuActualFourPairReadout pin source first second) {0,1} =
      caiFuActualMatchgateCoefficients source
        {first.succAbove (second.succAbove 0),
          first.succAbove (second.succAbove 1)} := by
  rw [caiFuActualFourPairReadout_coefficients]
  simp [Finset.map_insert, Finset.map_singleton]

/-- Every pair of distinct four-port positions occurs as the ordered
survivor pair of some two-zero-cap schedule. -/
theorem caiFuActualFourPairReadout_exists_schedule
    (i j : Fin 4) (hij : i < j) :
    ∃ (first : Fin 4) (second : Fin 3),
      first.succAbove (second.succAbove 0) = i ∧
      first.succAbove (second.succAbove 1) = j := by
  have h : ∀ i j : Fin 4, i < j →
      ∃ (first : Fin 4) (second : Fin 3),
        first.succAbove (second.succAbove 0) = i ∧
        first.succAbove (second.succAbove 1) = j := by decide
  exact h i j hij

/-- The off-diagonal entries vanish for an even source; the actual
binary readout is precisely `[vacuum, 0, pairValue]` in port order. -/
theorem caiFuActualFourPairReadout_even_table
    (pin : CaiFuZeroPinResource palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (first : Fin 4) (second : Fin 3)
    (x y : Fin 2) :
    (caiFuActualFourPairReadout pin source first second).sourceValue ![x,y] =
      if x = 0 ∧ y = 0 then
        caiFuActualMatchgateCoefficients source ∅
      else if x = 1 ∧ y = 1 then
        caiFuActualMatchgateCoefficients source
          {first.succAbove (second.succAbove 0),
            first.succAbove (second.succAbove 1)}
      else 0 := by
  have evenReadout : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients
        (caiFuActualFourPairReadout pin source first second)) :=
    by
      unfold caiFuActualFourPairReadout
      rw [caiFuActualOrderedZeroPin_coefficients,
        caiFuActualOrderedZeroPin_coefficients]
      exact (even.zero_pin first).zero_pin second
  have h00 : binaryWordOfSupport (∅ : Finset (Fin 2)) = ![0, 0] := by
    funext i
    fin_cases i <;> decide
  have h01 : binaryWordOfSupport ({1} : Finset (Fin 2)) = ![0, 1] := by
    funext i
    fin_cases i <;> decide
  have h10 : binaryWordOfSupport ({0} : Finset (Fin 2)) = ![1, 0] := by
    funext i
    fin_cases i <;> decide
  have h11 : binaryWordOfSupport ({0, 1} : Finset (Fin 2)) = ![1, 1] := by
    funext i
    fin_cases i <;> decide
  fin_cases x <;> fin_cases y
  · simpa [caiFuActualMatchgateCoefficients, h00]
      using (caiFuActualFourPairReadout_coefficients pin source first second ∅)
  · have h := evenReadout ({1} : Finset (Fin 2)) (by decide : Odd 1)
    simpa [caiFuActualMatchgateCoefficients, h01] using h
  · have h := evenReadout ({0} : Finset (Fin 2)) (by decide : Odd 1)
    simpa [caiFuActualMatchgateCoefficients, h10] using h
  · simpa [caiFuActualMatchgateCoefficients, h11]
      using caiFuActualFourPairReadout_pair pin source first second

end SymPlGH.Bridge
