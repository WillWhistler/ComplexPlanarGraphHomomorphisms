module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OppositeFlipAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedPortDiagonal
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularPaired
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57SparseCrossSignAlgebra

/-!
# The anti-diagonal crossover in Theorem 5.5

For a cleared opposite-determinant source, the top equals the
product of the two crossed coefficients. Their two inverse
diagonals give the literal crossover and are paid in the original
number field.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

private theorem caiFuOppositeAntiDiagonal_top
    {K : Type} [Field K] (table : (Fin 4 → Fin 2) → K)
    (vacuum : table ![0,0,0,0] = 1)
    (bZero : table ![0,0,1,1] = 0) (cZero : table ![1,1,0,0] = 0)
    (anti : CaiFuFourInnerAntiDiagonal table)
    (opposite : caiFuFourOuterDet table = -caiFuFourInnerDet table) :
    table ![1,1,1,1] = table ![0,1,0,1] * table ![1,0,1,0] := by
  simpa [caiFuFourOuterDet, caiFuFourInnerDet, vacuum, bZero, cZero, anti.1, anti.2]
    using opposite

/-- The cleared anti-diagonal case of Theorem 5.5 gives the literal
crossing in the two-diagonal extension and a paid query removing
both diagonal labels. -/
theorem caiFuTheorem55_oppositeAntiDiagonal_paidCrossing
    (P : Presentation 2)
    (caps : ActualEqualityCaps P.palette)
    (ternary : CaiFuEvenParityGateResource P.palette 2)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (vacuum : source.sourceValue ![0,0,0,0] = 1)
    (even : ∀ word, booleanHammingWeight word % 2 = 1 → source.sourceValue word = 0)
    (bZero : source.sourceValue ![0,0,1,1] = 0) (cZero : source.sourceValue ![1,1,0,0] = 0)
    (topNZ : source.sourceValue ![1,1,1,1] ≠ 0)
    (anti : CaiFuFourInnerAntiDiagonal source.sourceValue)
    (opposite : caiFuFourOuterDet source.sourceValue = -caiFuFourInnerDet source.sourceValue)
    (cap : PaletteFormalBoundary P.palette (fun _ : Fin 2 => false))
    (scale ratio : P.K) (scaleNZ : scale ≠ 0) (ratioNZ : ratio ≠ 0) (notRoot : ratio ^ 4 ≠ 1)
    (capValue : ∀ x y : Fin 2, cap.sourceValue ![x,y] =
      if x = y then (if x = 0 then scale else scale * ratio) else 0) :
    let R := caiFuMarkedRightDiagonalPresentation P 1 (source.sourceValue ![1,0,1,0])⁻¹
    let Q := caiFuMarkedRightDiagonalPresentation R 1 (source.sourceValue ![0,1,0,1])⁻¹
    (∃ crossing : PaletteFormalBoundary Q.palette (fun _ : Fin 4 => false),
      ∀ word, crossing.sourceValue word = if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0) ∧
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) := by
  let β := source.sourceValue ![0,1,0,1]
  let γ := source.sourceValue ![1,0,1,0]
  have top : source.sourceValue ![1,1,1,1] = β * γ :=
    caiFuOppositeAntiDiagonal_top source.sourceValue vacuum bZero cZero anti opposite
  have productNZ : β * γ ≠ 0 := top ▸ topNZ
  have betaNZ : β ≠ 0 := fun h => productNZ (by rw [h, zero_mul])
  have gammaNZ : γ ≠ 0 := fun h => productNZ (by rw [h, mul_zero])
  have alphaZero : source.sourceValue ![0,1,1,0] = 0 := anti.1
  have deltaZero : source.sourceValue ![1,0,0,1] = 0 := anti.2
  let sig₀ := guoWilliamsMarkedDiagonalSignature (1 : P.K) γ⁻¹
  let sig₁ := guoWilliamsMarkedDiagonalSignature (1 : P.K) β⁻¹
  let R := P.extend [] [sig₀]
  let Q := R.extend [] [sig₁]
  let caps₀ := caps.extendRight sig₀
  let caps₁ := caps₀.extendRight sig₁
  let first := caiFuActualRightDiagonalAt caps₀ 3 0 (source.extend [] [sig₀])
    (caiFuAppendedRightDiagonal P.palette γ⁻¹)
  let crossing := caiFuActualRightDiagonalAt caps₁ 3 1 (first.extend [] [sig₁])
    (caiFuAppendedRightDiagonal R.palette β⁻¹)
  have firstValue (word : Fin 4 → Fin 2) : first.sourceValue word =
      (if word 0 = 0 then 1 else γ⁻¹) * source.sourceValue word := by
    rw [caiFuActualRightDiagonalAt_value caps₀ 3 0 _ _ γ⁻¹
      (caiFuAppendedRightDiagonal_value P.palette γ⁻¹)]
    rw [PaletteFormalBoundary.extend_sourceValue]
  have crossingValue (word : Fin 4 → Fin 2) : crossing.sourceValue word =
      (if word 1 = 0 then 1 else β⁻¹) * ((if word 0 = 0 then 1 else γ⁻¹) * source.sourceValue word) := by
    rw [caiFuActualRightDiagonalAt_value caps₁ 3 1 _ _ β⁻¹
      (caiFuAppendedRightDiagonal_value R.palette β⁻¹)]
    rw [PaletteFormalBoundary.extend_sourceValue, firstValue]
  constructor
  · refine ⟨crossing, fun word => ?_⟩
    change (show P.K from crossing.sourceValue word) =
      if word 0 = word 2 ∧ word 1 = word 3 then 1 else 0
    rw [← caiFuSparseCrossTopTable_one_crossing, crossingValue]
    have words : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w % 2 = 1 ∨
        w = ![0,0,0,0] ∨ w = ![0,0,1,1] ∨ w = ![0,1,0,1] ∨ w = ![0,1,1,0] ∨
        w = ![1,0,0,1] ∨ w = ![1,0,1,0] ∨ w = ![1,1,0,0] ∨ w = ![1,1,1,1] := by decide
    rcases words word with odd | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have outside : ¬ (word = ![0,0,0,0] ∨ word = ![0,1,0,1] ∨ word = ![1,0,1,0]) ∧
          word ≠ ![1,1,1,1] :=
        (by decide : ∀ w : Fin 4 → Fin 2, booleanHammingWeight w % 2 = 1 →
          ¬ (w = ![0,0,0,0] ∨ w = ![0,1,0,1] ∨ w = ![1,0,1,0]) ∧ w ≠ ![1,1,1,1]) word odd
      simp [even word odd, caiFuSparseCrossTopTable, outside.1, outside.2]
    all_goals
      simp [caiFuSparseCrossTopTable, vacuum, bZero, cZero, alphaZero, deltaZero, top,
        show source.sourceValue ![0,1,0,1] = β from rfl, show source.sourceValue ![1,0,1,0] = γ from rfl,
        betaNZ, gammaNZ]
    field_simp
  · have left₀ (x y : Fin 2) : (caps.cap false).sourceValue ![x,y] = if x = y then 1 else 0 := by
      simpa using congrFun (caps.value false) ![x,y]
    have left₁ (x y : Fin 2) : (caps₀.cap false).sourceValue ![x,y] = if x = y then 1 else 0 := by
      simpa using congrFun (caps₀.value false) ![x,y]
    obtain ⟨remove₀⟩ := cai_fu_parity_diagonal_interpolation_finite_query P 1 γ⁻¹ ternary.boundary (caps.cap false)
      cap scale ratio scaleNZ ratioNZ notRoot ternary.actual_ternary_table left₀ capValue
    obtain ⟨remove₁⟩ := cai_fu_parity_diagonal_interpolation_finite_query R 1 β⁻¹
      (ternary.boundary.extend [] [sig₀]) (caps₀.cap false)
      (cap.extend [] [sig₀]) scale ratio scaleNZ ratioNZ notRoot ternary.actual_ternary_table left₁ capValue
    exact ⟨remove₀.comp remove₁⟩

end SymPlGH.Bridge
