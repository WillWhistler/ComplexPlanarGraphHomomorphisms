module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLemma56PairPhysical
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgatePairSquareResources
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57UniformUnitOuter
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57ZeroLowerTop

/-!
# The adjacent-pair alternatives in Cai–Fu Theorem 5.7

An ordered pair cap reads every pair coefficient. An adjacent unit
coefficient gives a literal right equality, so the Boolean
outer-block cases use the named left gates as inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (binaryWordOfSupport)

/-- The actual right resources selected by the four alternatives of
Cai–Fu Theorem 5.7, with their physical nonzero scalars. -/
inductive CaiFuTheorem57Resources (P : Presentation 2) : Prop where
  | diagonal
      (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
      (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
      (value : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0)
  | signAndPairedOne
      (sign pairedOne : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
      (signScale pairScale : P.K) (signNZ : signScale ≠ 0) (pairNZ : pairScale ≠ 0)
      (signValue : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
        if x = y then (if x = 0 then signScale else -signScale) else 0)
      (pairValue : ∀ x y : Fin 2, pairedOne.sourceValue ![x,y] =
        if x = 1 ∧ y = 1 then pairScale else 0)
  | crossover
      (crossing : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
      (scale : P.K) (scaleNZ : scale ≠ 0)
      (value : ∀ word, crossing.sourceValue word =
        scale * (if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0))
  | copyFour
      (copy : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
      (scale : P.K) (scaleNZ : scale ≠ 0)
      (value : ∀ word, copy.sourceValue word = scale * (caiFuCopySignature (F := P.K) 4).table word)

/-- Read the coefficient of any weight-two word as a physical diagonal. -/
theorem caiFuActualFourPairCap_atWord (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (word : Fin 4 → Fin 2) (weight : booleanHammingWeight word = 2) :
    ∃ cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false),
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then 1 else source.sourceValue word) else 0 := by
  obtain ⟨i, j, hij, form⟩ := (by
    decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w = 2 →
      ∃ i j : Fin 4, i < j ∧ binaryWordOfSupport {i,j} = w) word weight
  have atVacuum : caiFuActualMatchgateCoefficients source ∅ = 1 := by
    change source.sourceValue (binaryWordOfSupport ∅) = 1
    rw [show binaryWordOfSupport (∅ : Finset (Fin 4)) = ![0,0,0,0] by decide, vacuum]
  have atPair : caiFuActualMatchgateCoefficients source {i,j} = 1 * source.sourceValue word := by
    change source.sourceValue (binaryWordOfSupport {i,j}) = _
    rw [form, one_mul]
  obtain ⟨cap, read⟩ :=
    caiFuActualFourPairReadout_projectiveCap pin source even i j hij 1 (source.sourceValue word) atVacuum atPair
  exact ⟨cap, fun x y => by simpa only [one_mul] using read x y⟩

/-- Binary and ternary even-parity gates, together with a diagonal cap with entries `scale` and
    `scale * ratio` where `ratio ^ 2 = -1`, give the adjacent resources. -/
theorem CaiFuTheorem57Resources.of_square_minus_one (P : Presentation 2)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (square : ratio ^ 2 = -1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    CaiFuTheorem57Resources P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have eqValue (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  obtain ⟨sign, paired, signNZ, pairNZ, hsign, hpair⟩ :=
    caiFuActual_signAndDoubleOne_of_leftParity ternary.boundary cap binary.boundary eqValue
      ternary.actual_ternary_table scale ratio scaleNZ capValue square
  exact .signAndPairedOne sign paired (scale ^ 2) (scale ^ 4 * (2 * ratio ^ 3))
    signNZ pairNZ (fun x y => by rw [hsign]; split_ifs <;> simp) hpair

/-- When a pair coefficient is nonzero away from the fourth roots or
squares to minus one, its cap closes an alternative immediately.
The remaining coefficients are exactly zero or signs. -/
theorem caiFuTheorem57Pairs_signs_or_resources (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1) :
    (∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 →
      source.sourceValue word = 0 ∨ source.sourceValue word = 1 ∨ source.sourceValue word = -1) ∨
      CaiFuTheorem57Resources P := by
  by_cases exceptional : ∃ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 ∧
      source.sourceValue word ≠ 0 ∧ (source.sourceValue word) ^ 4 ≠ 1
  · obtain ⟨word, weight, nonzero, notRoot⟩ := exceptional
    obtain ⟨cap, read⟩ := caiFuActualFourPairCap_atWord P pin source even vacuum word weight
    exact Or.inr (.diagonal cap 1 (source.sourceValue word) one_ne_zero nonzero notRoot
      (fun x y => by simpa only [one_mul] using read x y))
  by_cases imaginary : ∃ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 ∧
      (source.sourceValue word) ^ 2 = -1
  · obtain ⟨word, weight, square⟩ := imaginary
    obtain ⟨cap, read⟩ := caiFuActualFourPairCap_atWord P pin source even vacuum word weight
    exact Or.inr (.of_square_minus_one P binary ternary cap 1 (source.sourceValue word) one_ne_zero square
      (fun x y => by simpa only [one_mul] using read x y))
  left
  intro word weight
  by_cases zero : source.sourceValue word = 0
  · exact Or.inl zero
  have root : (source.sourceValue word) ^ 4 = 1 := by
    by_contra notRoot
    exact exceptional ⟨word, weight, zero, notRoot⟩
  have square : (source.sourceValue word) ^ 2 = 1 ∨ (source.sourceValue word) ^ 2 = -1 := by
    apply sq_eq_one_iff.mp
    rwa [← pow_mul]
  exact Or.inr (sq_eq_one_iff.mp (square.resolve_right (fun h => imaginary ⟨word, weight, h⟩)))

/-- Complete the adjacent-pair case after the pair readouts. The
nonzero tracked adjacent coefficient is in positions 2 and 3.
The Boolean case reads a literal unit right equality when needed. -/
theorem caiFuTheorem57Resources_of_adjacent (P : Presentation 2)
    (pin : CaiFuZeroPinResource P.palette)
    (binary : CaiFuEvenParityGateResource P.palette 1)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (pairs : ∀ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 →
      source.sourceValue word = 0 ∨ source.sourceValue word = 1 ∨ source.sourceValue word = -1)
    (adjacent : source.sourceValue ![0,0,1,1] ≠ 0) :
    CaiFuTheorem57Resources P := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  have physicalEven := CaiFuCoefficientEvenParity.actual_even_bits source even
  have leftWire (x y : Fin 2) : binary.boundary.sourceValue ![x,y] = if x = y then 1 else 0 := by
    simpa using congrFun (binary.binary_cap_table P.palette) ![x,y]
  have adjacentSquare : (source.sourceValue ![0,0,1,1]) ^ 2 = 1 := by
    rcases (pairs ![0,0,1,1] (by decide)).resolve_left adjacent with h | h <;> rw [h] <;> norm_num
  have determinant : caiFuFourOuterDet source.sourceValue - caiFuFourInnerDet source.sourceValue ≠ 0 := by
    intro zero
    apply outside
    apply (caiFuActualEvenFour_matchgate_iff_determinants source even vacuum).mpr
    have eq := sub_eq_zero.mp zero
    simpa [caiFuFourOuterDet, caiFuFourInnerDet, vacuum] using eq
  have signCase (sign : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
      (scale : P.K) (scaleNZ : scale ≠ 0)
      (read : ∀ x y : Fin 2, sign.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else -scale) else 0) : CaiFuTheorem57Resources P := by
    obtain ⟨paired, pairedScale, pairedNZ, pairValue⟩ :=
      caiFuLemma56Physical_pairedOne pin binary sign source physicalEven vacuum
        adjacentSquare determinant scale scaleNZ read
    exact .signAndPairedOne sign paired scale pairedScale scaleNZ pairedNZ read pairValue
  by_cases negative : ∃ word : Fin 4 → Fin 2, booleanHammingWeight word = 2 ∧ source.sourceValue word = -1
  · obtain ⟨word, weight, value⟩ := negative
    obtain ⟨sign, read⟩ := caiFuActualFourPairCap_atWord P pin source even vacuum word weight
    exact signCase sign 1 one_ne_zero (fun x y => by rw [read, value])
  have booleanPairs (word : Fin 4 → Fin 2) (weight : booleanHammingWeight word = 2) :
      source.sourceValue word = 0 ∨ source.sourceValue word = 1 := by
    rcases pairs word weight with zero | one | neg
    · exact Or.inl zero
    · exact Or.inr one
    · exact (negative ⟨word, weight, neg⟩).elim
  have b : source.sourceValue ![0,0,1,1] = 1 :=
    (booleanPairs _ (by decide)).resolve_left adjacent
  have ratioTwo (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
      (read : ∀ x y : Fin 2, cap.sourceValue ![x,y] = if x = y then if x = 0 then 1 else 2 else 0) :
      CaiFuTheorem57Resources P :=
    .diagonal cap 1 2 one_ne_zero (by norm_num) (by norm_num) (fun x y => by simp only [one_mul]; exact read x y)
  rcases booleanPairs ![1,1,0,0] (by decide) with c | c
  · by_cases d : source.sourceValue ![1,1,1,1] = 0
    · obtain ⟨cap, read⟩ := caiFuTheorem57ZeroLowerAndTop_exists_diagonal source pin binary.boundary
        leftWire even outside vacuum b c d booleanPairs
      exact ratioTwo cap read
    · rcases caiFuTheorem57ZeroLowerNonzeroTop_diagonalOrSign source binary.boundary
        leftWire physicalEven vacuum b c d with ⟨cap, scale, ratio, scaleNZ, ratioNZ, nonroot, read⟩ | ⟨sign, read⟩
      · exact .diagonal cap scale ratio scaleNZ ratioNZ nonroot read
      · exact signCase sign 1 one_ne_zero read
  · by_cases uniform : source.sourceValue ![0,1,1,0] = source.sourceValue ![0,1,0,1] ∧
        source.sourceValue ![0,1,1,0] = source.sourceValue ![1,0,1,0] ∧
        source.sourceValue ![0,1,1,0] = source.sourceValue ![1,0,0,1]
    · obtain ⟨wire, wireRead⟩ := caiFuActualFourPairCap_atWord P pin source even vacuum
        ![0,0,1,1] (by decide)
      have rightWire (x y : Fin 2) : wire.sourceValue ![x,y] = if x = y then 1 else 0 := by
        simp [wireRead, b]
      have parity (output x y : Fin 2) : ternary.boundary.sourceValue ![output,x,y] =
          if (x.val + y.val + output.val) % 2 = 0 then 1 else 0 := by
        rw [ternary.actual_ternary_table]
        fin_cases output <;> fin_cases x <;> fin_cases y <;>
          simp [caiFuEvenParitySignature, booleanHammingWeight, Fin.sum_univ_three]
      rcases caiFuTheorem57UniformUnitOuter_copyOrDiagonal source binary.boundary wire ternary.boundary
        leftWire rightWire parity even outside vacuum b c (booleanPairs _ (by decide))
        uniform.1.symm uniform.2.1.symm uniform.2.2.symm with
          ⟨copy, scale, scaleNZ, read⟩ | ⟨cap, scale, ratio, scaleNZ, ratioNZ, kind, read⟩
      · exact .copyFour copy scale scaleNZ read
      · rcases kind with nonroot | negative | imaginary
        · exact .diagonal cap scale ratio scaleNZ ratioNZ nonroot read
        · exact signCase cap scale scaleNZ (fun x y => by simp [read, negative])
        · exact .of_square_minus_one P binary ternary cap scale ratio scaleNZ imaginary read
    · obtain ⟨cap, read⟩ := caiFuTheorem57UnitOuter_mixedMiddle_exists_diagonal source pin binary.boundary
        leftWire physicalEven vacuum b c booleanPairs uniform
      exact ratioTwo cap read

end SymPlGH.Bridge
