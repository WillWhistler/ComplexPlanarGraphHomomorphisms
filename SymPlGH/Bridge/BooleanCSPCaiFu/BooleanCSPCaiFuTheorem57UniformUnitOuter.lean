module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57AllPairsOne
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossDiagonal

/-!
# Uniform Boolean middle coefficients with unit outer pairs

The equal-state trace gives the ratio `(1+d)/2`. At (d=-1),
the zero middle block gives scaled equality, and the unit middle
block gives a scaled ratio-two diagonal by the adjacent parity merge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

/-- A normalized nonmatchgate with unit outer pairs and uniform
Boolean middle coefficients gives a scaled right four-copy or a
right diagonal in one of the three resource branches of Theorem 5.7. -/
theorem caiFuTheorem57UniformUnitOuter_copyOrDiagonal
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (leftWire : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (rightWire : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (gate : PaletteFormalBoundary palette (fun _ : Fin 3 => true))
    (leftWireValue : ∀ x y : Fin 2, leftWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (rightWireValue : ∀ x y : Fin 2, rightWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (gateValue : ∀ output x y : Fin 2, gate.sourceValue ![output,x,y] =
      if (x.val + y.val + output.val) % 2 = 0 then 1 else 0)
    (even : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (outerRight : source.sourceValue ![0,0,1,1] = 1)
    (outerLeft : source.sourceValue ![1,1,0,0] = 1)
    (alpha : source.sourceValue ![0,1,1,0] = 0 ∨ source.sourceValue ![0,1,1,0] = 1)
    (beta : source.sourceValue ![0,1,0,1] = source.sourceValue ![0,1,1,0])
    (gamma : source.sourceValue ![1,0,1,0] = source.sourceValue ![0,1,1,0])
    (delta : source.sourceValue ![1,0,0,1] = source.sourceValue ![0,1,1,0]) :
    (∃ (copy : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) (scale : K),
      scale ≠ 0 ∧ ∀ word, copy.sourceValue word = scale * (caiFuCopySignature (F := K) 4).table word) ∨
    (∃ (cap : PaletteFormalBoundary palette (fun _ : Fin 2 => false)) (scale ratio : K),
      scale ≠ 0 ∧ ratio ≠ 0 ∧ (ratio ^ 4 ≠ 1 ∨ ratio = -1 ∨ ratio ^ 2 = -1) ∧
      ∀ x y : Fin 2, cap.sourceValue ![x,y] =
        if x = y then (if x = 0 then scale else scale * ratio) else 0) := by
  let d := source.sourceValue ![1,1,1,1]
  let ratio := (1 + d) / 2
  have evenBits := CaiFuCoefficientEvenParity.actual_even_bits source even
  have dNeOne : d ≠ 1 := by
    intro atOne
    apply outside
    apply (caiFuActualEvenFour_matchgate_iff_determinants source even vacuum).mpr
    change d - source.sourceValue ![0,0,1,1] * source.sourceValue ![1,1,0,0] = _
    rw [atOne, outerRight, outerLeft, beta, gamma, delta]
    ring
  by_cases vanish : ratio = 0
  · have sumZero : 1 + d = 0 := (div_eq_zero_iff).mp vanish |>.resolve_right (by norm_num)
    have dNeg : d = -1 := by linear_combination sumZero
    rcases alpha with zeros | ones
    · obtain ⟨copy, read⟩ := caiFuTheorem57ZeroMiddle_topNegOne_exists_scaledCopyFour source
        leftWire leftWireValue evenBits vacuum outerRight zeros (beta.trans zeros)
        (gamma.trans zeros) (delta.trans zeros) outerLeft dNeg
      exact Or.inl ⟨copy, 2, by norm_num, read⟩
    · have pairs (word : Fin 4 → Fin 2) (weight : booleanHammingWeight word = 2) :
          source.sourceValue word = 1 := by
        have cases := (by decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w = 2 →
          w = ![0,0,1,1] ∨ w = ![0,1,0,1] ∨ w = ![0,1,1,0] ∨
            w = ![1,0,0,1] ∨ w = ![1,0,1,0] ∨ w = ![1,1,0,0]) word weight
        rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact outerRight
        · exact beta.trans ones
        · exact ones
        · exact delta.trans ones
        · exact gamma.trans ones
        · exact outerLeft
      obtain ⟨cap, read⟩ := caiFuTheorem57AllPairsOne_topNegOne_exists_diagonal source leftWire rightWire
        gate leftWireValue rightWireValue gateValue evenBits vacuum pairs dNeg
      refine Or.inr ⟨cap, 4, 2, by norm_num, by norm_num, Or.inl (by norm_num), fun x y => ?_⟩
      norm_num [read]
  · have ratioNeOne : ratio ≠ 1 := by
      intro atOne
      apply dNeOne
      have sum := (div_eq_iff (by norm_num : (2 : K) ≠ 0)).mp atOne
      linear_combination sum
    have classify : ratio ^ 4 ≠ 1 ∨ ratio = -1 ∨ ratio ^ 2 = -1 := by
      by_cases root : ratio ^ 4 = 1
      · have square : ratio ^ 2 = 1 ∨ ratio ^ 2 = -1 := by
          apply sq_eq_one_iff.mp
          rwa [← pow_mul]
        exact Or.inr (square.elim (fun h => Or.inl ((sq_eq_one_iff.mp h).resolve_left ratioNeOne)) Or.inr)
      · exact Or.inl root
    let cap := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false source leftWire
    refine Or.inr ⟨cap, 2, ratio, by norm_num, vanish, classify, fun x y => ?_⟩
    have times : 2 * ratio = 1 + d := by
      dsimp only [ratio]
      rw [mul_comm, div_mul_cancel₀ _ (by norm_num)]
    rw [times]
    dsimp only [cap]
    rw [caiFuFourEqualityCapLast_value false source leftWire leftWireValue]
    fin_cases x <;> fin_cases y <;>
      simp [d, vacuum, outerRight, outerLeft, evenBits ![0,1,0,0] (by decide),
        evenBits ![1,0,0,0] (by decide), evenBits ![0,1,1,1] (by decide), evenBits ![1,0,1,1] (by decide)]
    norm_num

end SymPlGH.Bridge
