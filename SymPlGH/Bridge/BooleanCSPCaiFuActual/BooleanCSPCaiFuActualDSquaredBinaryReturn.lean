module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredPrefixPath

/-!
# Binary terminal of the even zero-vacuum normalization

At arity two, even support and a zero vacuum force a nonzero source
to be a scaled double-one point. The checked binary D-squared
attachment flips both ports; actual equality caps return its left
outputs to the original all-right order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement

variable {K : Type} [Field K] {palette : Palette K 2}

theorem binaryLeft_mixedWord :
    (fun _ : Fin 2 => true) =
      Fin.append (fun _ : Fin 0 => false)
        (fun _ : Fin 2 => true) := by
  funext i
  fin_cases i <;> rfl

/-- The binary D-squared attachment returned to an all-right
boundary by two unit equality collars. -/
noncomputable def caiFuActualBinaryPairFlipRight
    (caps : ActualEqualityCaps palette)
    (source pure : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  caiFuActualMixedPairReturnRight 0 caps
    ((caiFuActualBinaryPairFlip source pure gate).relabelColour
      binaryLeft_mixedWord)

/-- The table of the right pair-flip gadget is a scalar times the source table at the flipped bits. -/
theorem caiFuActualBinaryPairFlipRight_table
    (caps : ActualEqualityCaps palette)
    (source pure : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (gate : CaiFuEvenParityGateResource palette 2)
    (scalar : K)
    (hvalue : pure.sourceValue (fun _ => 1) = scalar)
    (honly : ∀ bits, pure.sourceValue bits ≠ 0 →
      bits = fun _ => 1)
    (x y : Fin 2) :
    (caiFuActualBinaryPairFlipRight caps source pure gate).sourceValue
        ![x,y] =
      scalar * source.sourceValue
        ![caiFuPairFlipBit x, caiFuPairFlipBit y] := by
  unfold caiFuActualBinaryPairFlipRight
  rw [caiFuActualMixedPairReturnRight_value,
    PaletteFormalBoundary.sourceValue_relabelColour]
  exact caiFuActualBinaryPairFlip_table source pure gate scalar
    hvalue honly x y

private theorem binaryEvenZeroSource_only11
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0)
    (bits : Fin 2 → Fin 2)
    (hbits : source.sourceValue bits ≠ 0) :
    bits = fun _ => 1 := by
  have hweight := evenSupport bits hbits
  have hweight' : ((bits 0).val + (bits 1).val) % 2 = 0 := by
    simpa [booleanHammingWeight, Fin.sum_univ_two] using hweight
  have hnot00 : ¬ ((bits 0).val = 0 ∧ (bits 1).val = 0) := by
    intro hzero
    have hword : bits = fun _ => 0 := by
      funext i
      fin_cases i
      · apply Fin.ext
        exact hzero.1
      · apply Fin.ext
        exact hzero.2
    rw [hword, vacuumZero] at hbits
    exact hbits rfl
  have hfirst : (bits 0).val = 1 := by
    have hbound0 := (bits 0).isLt
    have hbound1 := (bits 1).isLt
    omega
  have hsecond : (bits 1).val = 1 := by
    have hbound0 := (bits 0).isLt
    have hbound1 := (bits 1).isLt
    omega
  funext i
  fin_cases i
  · exact Fin.ext hfirst
  · exact Fin.ext hsecond

private theorem binaryFlip_eq_xor_ones
    (bits : Fin 2 → Fin 2) :
    ![caiFuPairFlipBit (bits 0), caiFuPairFlipBit (bits 1)] =
      binaryXor bits (fun _ => 1) := by
  funext i
  have hflip : ∀ bit : Fin 2, caiFuPairFlipBit bit = bit + 1 := by
    decide
  fin_cases i <;> simp [binaryXor, hflip]

/-- Full binary terminal: the selected supported point is necessarily
11, and the all-right output has a nonzero vacuum. -/
theorem caiFuActual_zeroVacuum_binaryNormalize
    (palette : Palette K 2)
    (gate : CaiFuEvenParityGateResource palette 2)
    (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (scalar : K)
      (normalized : PaletteFormalBoundary palette
        (fun _ : Fin 2 => false)),
      scalar = source.sourceValue (fun _ => 1) ∧
      scalar ≠ 0 ∧
      (∀ bits, normalized.sourceValue bits =
        scalar * source.sourceValue
          (binaryXor bits (fun _ => 1))) ∧
      normalized.sourceValue (fun _ => 0) ≠ 0 := by
  obtain ⟨point, hpoint⟩ := nonzero
  have honly := binaryEvenZeroSource_only11 source vacuumZero evenSupport
  have hpoint11 : point = fun _ => 1 := honly point hpoint
  have hscalar : source.sourceValue (fun _ => 1) ≠ 0 := by
    rw [← hpoint11]
    exact hpoint
  let normalized := caiFuActualBinaryPairFlipRight caps source source gate
  refine ⟨source.sourceValue (fun _ => 1), normalized, rfl,
    hscalar, ?_, ?_⟩
  · intro bits
    have hbits : bits = ![bits 0, bits 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hbits]
    rw [caiFuActualBinaryPairFlipRight_table caps source source gate
      (source.sourceValue (fun _ => 1)) rfl honly]
    rw [binaryFlip_eq_xor_ones]
    exact congrArg
      (fun word : Fin 2 → Fin 2 =>
        source.sourceValue (fun _ => 1) *
          source.sourceValue (binaryXor word (fun _ => 1)))
      hbits
  · have hvalue : normalized.sourceValue (fun _ => 0) =
        source.sourceValue (fun _ => 1) *
          source.sourceValue (fun _ => 1) := by
      rw [show (fun _ : Fin 2 => (0 : Fin 2)) = ![0,0] by
        funext i; fin_cases i <;> rfl]
      rw [caiFuActualBinaryPairFlipRight_table caps source source gate
        (source.sourceValue (fun _ => 1)) rfl honly]
      have hones : ![caiFuPairFlipBit (0 : Fin 2),
          caiFuPairFlipBit (0 : Fin 2)] =
          (fun _ : Fin 2 => 1) := by
        funext i
        fin_cases i <;> decide
      rw [hones]
    rw [hvalue]
    exact mul_ne_zero hscalar hscalar

/-- The binary terminal using only the listed actual left EQ₄ and
right EQ₂ resources for the shore-return collars. -/
theorem caiFuActual_zeroVacuum_binaryNormalize_of_eqFour
    (palette : Palette K 2)
    (gate : CaiFuEvenParityGateResource palette 2)
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin 2 => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (evenSupport : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 0) :
    ∃ (scalar : K)
      (normalized : PaletteFormalBoundary palette
        (fun _ : Fin 2 => false)),
      scalar = source.sourceValue (fun _ => 1) ∧
      scalar ≠ 0 ∧
      (∀ bits, normalized.sourceValue bits =
        scalar * source.sourceValue
          (binaryXor bits (fun _ => 1))) ∧
      normalized.sourceValue (fun _ => 0) ≠ 0 :=
  caiFuActual_zeroVacuum_binaryNormalize palette gate
    (caiFuTernaryParityTransferCaps eqFour rightEq hfour hright)
    source nonzero vacuumZero evenSupport

end SymPlGH.Bridge
