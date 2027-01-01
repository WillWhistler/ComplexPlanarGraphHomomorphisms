module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuParityHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEqualityCapsFromTwo
public import SymPlGH.Bridge.PaletteActual.PaletteActualBoundaryMirrorTurnWord

/-!
# The four-port equality alternative of Cai–Fu Theorem 5.7

A supplied right EQ₄ and the three left low-parity gates give the
opposite-shore resources of Theorem 4.9. A scaled right EQ₄ is paid
through the fixed-signature substitution query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

noncomputable section

private def turnHomogeneousShore {F : Type} [Field F] {palette : Palette F 2}
    (n : ℕ) (side : Bool) (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => side)) :
    PaletteFormalBoundary palette (fun _ : Fin (n + 2) => !side) :=
  let boundary : ActualWordBoundary palette (n + 2) := ⟨fun _ => side, source⟩
  (boundary.turnRotateN caps (n + 2)).diagram.relabelColour (boundary.turnRotateN_full_word caps)

private theorem turnHomogeneousShore_value {F : Type} [Field F] {palette : Palette F 2}
    (n : ℕ) (side : Bool) (caps : ActualEqualityCaps palette)
    (source : PaletteFormalBoundary palette (fun _ : Fin (n + 2) => side)) :
    (turnHomogeneousShore n side caps source).sourceValue = source.sourceValue := by
  unfold turnHomogeneousShore
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  exact (⟨fun _ => side, source⟩ : ActualWordBoundary palette (n + 2)).sourceValue_turnRotateN_full caps

/-- Actual right EQ₄ and the three named-shore low-parity tables
supply the parity-hardness resources in the original presentation. -/
theorem caiFuParity_structuredHard_of_rightCopyFour (P : Presentation 2)
    (copyRight : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (leftPin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (leftWire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (leftParity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (rightCopyValue : copyRight.sourceValue = (caiFuCopySignature (F := P.K) 4).table)
    (leftPinValue : ∀ bit : Fin 2, leftPin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (leftWireValue : ∀ x y : Fin 2, leftWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (leftParityValue : leftParity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  let rightWire := PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false copyRight leftWire
  have rightWireValue (x y : Fin 2) : rightWire.sourceValue ![x,y] = if x = y then 1 else 0 := by
    change (PaletteFormalBoundary.attachOppositeBinaryCapLast 2 false copyRight leftWire).sourceValue ![x,y] = _
    rw [caiFuCopyFour_binaryCapLast_value false copyRight leftWire rightCopyValue x y, leftWireValue]
    simp
  let caps := caiFuActualEqualityCapsFromTwo leftWire rightWire leftWireValue rightWireValue
  let eqFour := turnHomogeneousShore 2 false caps copyRight
  let rightParity := turnHomogeneousShore 1 true caps leftParity
  let rightPin := rightFanPinLast P.palette 0 rightWire leftPin
  have copyValue : eqFour.sourceValue = (caiFuCopySignature (F := P.K) 4).table :=
    (turnHomogeneousShore_value 2 false caps copyRight).trans rightCopyValue
  have parityValue : rightParity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table :=
    (turnHomogeneousShore_value 1 true caps leftParity).trans leftParityValue
  have pinValue (bit : Fin 2) : rightPin.sourceValue ![bit] = if bit = 0 then 1 else 0 := by
    change (rightFanPinLast P.palette 0 rightWire leftPin).sourceValue ![bit] = _
    rw [rightFanPinLast_sourceValue_of_delta P.palette 0 rightWire leftPin 0 leftPinValue]
    have word : Fin.append ![bit] ![0] = (![bit,0] : Fin 2 → Fin 2) := by
      funext j
      fin_cases j <;> rfl
    rw [word, rightWireValue]
  exact caiFuParity_structuredHard P eqFour rightWire rightPin rightParity
    copyValue rightWireValue pinValue parityValue m source parityClass supported outside

/-- A paid right EQ₄ query supplies the copy resource for parity hardness. -/
theorem caiFuParity_structuredHard_of_rightCopyFourFiniteQuery (P : Presentation 2)
    (leftPin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (leftWire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (leftParity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (leftPinValue : ∀ bit : Fin 2, leftPin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (leftWireValue : ∀ x y : Fin 2, leftWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (leftParityValue : leftParity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source))
    (removeCopy : let Q := P.extend [] [caiFuCopySignature (F := P.K) 4]
      StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
        (valueBitEncoding P) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P)) :
    CaiFuStructuredPlanarHard P := by
  let sig := caiFuCopySignature (F := P.K) 4
  let Q := P.extend [] [sig]
  let row := caiFuAppendedNamedRightTable P sig
  have hard := caiFuParity_structuredHard_of_rightCopyFour Q row.boundary
    (leftPin.extend [] [sig]) (leftWire.extend [] [sig]) (leftParity.extend [] [sig])
    (funext row.boundary_table) leftPinValue leftWireValue leftParityValue
    m (source.extend [] [sig]) parityClass supported outside
  exact hard.of_finite_query removeCopy

/-- Theorem 5.7(D) with exact scalar recovery for every occurrence
of the temporary unit right equality. -/
theorem caiFuParity_structuredHard_of_scaledRightCopyFour (P : Presentation 2)
    (copyRight : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (leftPin : PaletteFormalBoundary P.palette (fun _ : Fin 1 => true))
    (leftWire : PaletteFormalBoundary P.palette (fun _ : Fin 2 => true))
    (leftParity : PaletteFormalBoundary P.palette (fun _ : Fin 3 => true))
    (scale : P.K) (nonzero : scale ≠ 0)
    (rightCopyValue : ∀ word, copyRight.sourceValue word =
      scale * (caiFuCopySignature (F := P.K) 4).table word)
    (leftPinValue : ∀ bit : Fin 2, leftPin.sourceValue (fun _ : Fin 1 => bit) = if bit = 0 then 1 else 0)
    (leftWireValue : ∀ x y : Fin 2, leftWire.sourceValue ![x,y] = if x = y then 1 else 0)
    (leftParityValue : leftParity.sourceValue = (caiFuEvenParitySignature (F := P.K) 3).table)
    (m : ℕ) (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parityClass : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parityClass.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    CaiFuStructuredPlanarHard P := by
  exact caiFuParity_structuredHard_of_rightCopyFourFiniteQuery P leftPin leftWire leftParity
    leftPinValue leftWireValue leftParityValue m source parityClass supported outside
    (caiFuRightSignatureStructuredFiniteQuery P (caiFuCopySignature 4) copyRight scale nonzero rightCopyValue)

end

end SymPlGH.Bridge
