module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57CyclicAdjacent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDirectZeroTop
/-!
# Physical classification of the normalized four-port source

The adjacent case is covered in cyclic order. When all four
adjacent coefficients vanish, the crossed pair either has zero
product or can be dressed to unit coefficients. In the latter case
the ordered normalized top selects the actual resource.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (binaryWordOfSupport binaryOneCount_wordOfSupport)

private theorem caiFuSparseCross_exists_normalizedBoundary
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (shape : CaiFuSparseCrossSignSource source) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false),
      child.sourceValue = caiFuSparseCrossTopTable (caiFuSparseCrossTop source) := by
  have fromSign
      (word : Fin 4 → Fin 2) (weight : booleanHammingWeight word = 2)
      (negative : source.sourceValue word = -1) :
      ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false),
        child.sourceValue = caiFuSparseCrossTopTable (caiFuSparseCrossTop source) := by
    obtain ⟨sign, read⟩ := caiFuActualFourPairCap_atWord P pin source even shape.vacuum word weight
    refine ⟨caiFuSparseCrossDirectDressed binary sign source, ?_⟩
    have signed (x y : Fin 2) : sign.sourceValue ![x,y] =
        if x = y then (if x = 0 then (1 : P.K) else -1) else 0 := by
      rw [read, negative]
    simpa [caiFuSparseCrossChargedScale] using
      (caiFuSparseCrossDirectDressed_topTable binary sign source 1 signed shape)
  rcases shape.betaSign with beta | beta
  · rcases shape.gammaSign with gamma | gamma
    · refine ⟨source, ?_⟩
      have normalized := caiFuSparseCrossNormalizedTable_eq source.sourceValue shape.even shape.vacuum
        shape.outerRight shape.innerLeft shape.innerRight shape.outerLeft
        (by simp [beta]) (by simp [gamma])
      have same : caiFuSparseCrossNormalizedTable source.sourceValue = source.sourceValue := by
        funext word
        simp [caiFuSparseCrossNormalizedTable, beta, gamma]
      rw [same] at normalized
      exact normalized
    · exact fromSign ![1,0,1,0] (by decide) gamma
  · exact fromSign ![0,1,0,1] (by decide) beta

private theorem caiFuTheorem57Resources_of_crossedSigns
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (shape : CaiFuSparseCrossSignSource source) :
    CaiFuTheorem57Resources P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  obtain ⟨normalized, exactTop⟩ := caiFuSparseCross_exists_normalizedBoundary P pin binary source even shape
  let t := caiFuSparseCrossTop source
  have leftWireValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  let cap := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false normalized binary.boundary
  have capValue (x y : Fin 2) : cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then 1 else t) else 0 := by
    dsimp only [cap]
    rw [caiFuFourEqualityCapLast_value false normalized binary.boundary leftWireValue,
      exactTop]
    fin_cases x <;> fin_cases y <;> simp [caiFuSparseCrossTopTable, t]
  rcases shape.top_cases_of_nonmatchgate source outside with zero | unit | imaginary | ⟨nonzero, nonroot⟩
  · have vacuum : normalized.sourceValue ![0,0,0,0] = 1 := by rw [exactTop]; simp [caiFuSparseCrossTopTable]
    have normalizedEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients normalized) := by
      intro support odd
      let word := binaryWordOfSupport support
      have weight : booleanHammingWeight word % 2 = 1 := by
        rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport]
        exact Nat.odd_iff.mp odd
      obtain ⟨badLow, badTop⟩ :=
        (by decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w % 2 = 1 →
          ¬ (w = ![0,0,0,0] ∨ w = ![0,1,0,1] ∨ w = ![1,0,1,0]) ∧ w ≠ ![1,1,1,1]) word weight
      change normalized.sourceValue word = 0
      rw [exactTop]
      simp [caiFuSparseCrossTopTable, badLow, badTop]
    obtain ⟨rightWire, rightRead⟩ := caiFuActualFourPairCap_atWord P pin normalized normalizedEven vacuum
      ![0,1,0,1] (by decide)
    have rightWireValue (x y : Fin 2) : rightWire.sourceValue ![x,y] = if x = y then 1 else 0 := by
      rw [rightRead, exactTop]
      simp [caiFuSparseCrossTopTable]
    let row := caiFuSparseZeroMergedRight normalized ternary rightWire
    have rowValue : row.sourceValue = fun word => (1 : P.K) * caiFuSparseZeroThreePointTable word := by
      have read := caiFuSparseZeroMergedRight_table_scaled normalized ternary rightWire
        1 1 rightWireValue (fun word => by simp [exactTop, zero])
      simpa only [one_mul] using read
    exact .diagonal (caiFuTwoCopyPhysical P.palette row row binary.boundary binary.boundary)
      1 2 one_ne_zero (by norm_num) (by norm_num)
      (fun x y => by simpa only [one_pow, one_mul] using
        caiFuSparseZeroThreePoint_scaledDiagonal row binary.boundary leftWireValue 1 rowValue x y)
  · refine .crossover normalized 1 one_ne_zero (fun word => ?_)
    rw [exactTop, unit, caiFuSparseCrossTopTable_one_crossing, one_mul]
  · exact .of_square_minus_one P binary ternary cap 1 t one_ne_zero imaginary
      (fun x y => by simpa only [one_mul] using capValue x y)
  · exact .diagonal cap 1 t one_ne_zero nonzero nonroot
      (fun x y => by simpa only [one_mul] using capValue x y)

/-- Every normalized even four-port nonmatchgate yields one of the
four physical resources in Cai–Fu Theorem 5.7. The actual left
zero pin and binary and ternary parity gates suffice. -/
theorem caiFuTheorem57Resources_of_normalizedFour
    (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    CaiFuTheorem57Resources P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  by_cases adjacent : source.sourceValue ![0,0,1,1] ≠ 0 ∨ source.sourceValue ![0,1,1,0] ≠ 0 ∨
      source.sourceValue ![1,1,0,0] ≠ 0 ∨ source.sourceValue ![1,0,0,1] ≠ 0
  · exact caiFuTheorem57Resources_of_any_adjacent P pin binary ternary source even vacuum outside adjacent
  push Not at adjacent
  obtain ⟨outerRight, innerLeft, outerLeft, innerRight⟩ := adjacent
  rcases caiFuTheorem57Pairs_signs_or_resources P pin binary ternary source even vacuum with pairs | done
  · by_cases cross : source.sourceValue ![0,1,0,1] * source.sourceValue ![1,0,1,0] = 0
    · have leftWireValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
        simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
      rcases caiFuTheorem57SparseCross_copyOrDiagonal source binary.boundary leftWireValue even
        vacuum outerRight innerLeft innerRight outerLeft cross outside with
        ⟨copy, read⟩ | ⟨cap, nonzero, nonroot, read⟩
      · exact .copyFour copy 1 one_ne_zero (fun word => by rw [read, one_mul])
      · exact .diagonal cap 1 (source.sourceValue ![1,1,1,1]) one_ne_zero nonzero nonroot
          (fun x y => by simpa only [one_mul] using read x y)
    · have betaNZ : source.sourceValue ![0,1,0,1] ≠ 0 := fun zero => cross (by rw [zero, zero_mul])
      have gammaNZ : source.sourceValue ![1,0,1,0] ≠ 0 := fun zero => cross (by rw [zero, mul_zero])
      exact caiFuTheorem57Resources_of_crossedSigns P pin binary ternary source even outside
        ⟨CaiFuCoefficientEvenParity.actual_even_bits source even, vacuum, outerRight, innerLeft,
          innerRight, outerLeft, (pairs _ (by decide)).resolve_left betaNZ,
          (pairs _ (by decide)).resolve_left gammaNZ⟩
  · exact done

end SymPlGH.Bridge
