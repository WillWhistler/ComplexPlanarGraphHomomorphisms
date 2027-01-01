module

public import SymPlGH.Bridge.PaletteActual.PaletteActualDiagonalIdentifyLast
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentCanonicalCode

/-!
# Source-paid physical identification of the last two arguments

The public source supplies the complete actual two-wire crossing, the
complete diagonal constraint and a complete actual inverse-curl code.
The corresponding standard TM2 steps print the wide crossing, compose,
trace, and correct its diagonal weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The source-paid crossing at the last adjacent cable slot. -/
noncomputable def actualAdjacentLastCode
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    ActualPaletteFixedWidthOperator palette (left + 2) :=
  actualAdjacentCanonicalCode palette signatureEncoding
    (left + 1) (Fin.last left) crossing hactual

/-- If the crossing gadget has the weighted swap matrix of `weight`, the adjacent last code has the
    adjacent weighted swap matrix of `weight` at offset `left`. -/
theorem actualAdjacentLastCode_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight) :
    (actualAdjacentLastCode palette signatureEncoding left
      crossing hactual).val.operatorMatrix =
        adjacentWeightedSwapMatrix left 0 weight := by
  have h := actualAdjacentCanonicalCode_matrix
    palette signatureEncoding (left + 1) (Fin.last left)
    weight crossing hactual hmatrix
  have hslot :
      (adjacentSlotOfFin (left + 1) (Fin.last left)).matrix weight =
        adjacentWeightedSwapMatrix left 0 weight := by
    have hs : adjacentSlotOfFin (left + 1) (Fin.last left) =
        (⟨left, 0, by omega⟩ : AdjacentCableSlot (left + 2)) := by
      simp [adjacentSlotOfFin, Fin.last]
    rw [hs]
    rfl
  exact h.trans hslot

/-- The checked wide crossing, vertical composite, and last-wire trace
are three source-paid standard TM2 calls. The result is still an actual
fixed-palette diagonal, with the curl weight left visible. -/
theorem actualPaletteIdentifyLast_weighted_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (left : ℕ)
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (table : (Fin (left + 2) → Domain d) → F)
    (diagonal : ActualPaletteFixedWidthOperator palette (left + 2))
    (hdiagonal : diagonal.val.operatorMatrix =
      Matrix.diagonal table) :
    let wide := actualAdjacentLastCode palette signatureEncoding left
      crossing hactual
    let composedInput : ActualPaletteAnyWidthVerticalInput palette :=
      ⟨⟨left + 2, (diagonal.val, wide.val)⟩,
        ⟨diagonal.property, wide.property⟩⟩
    let composed := (actualPaletteAnyWidthVerticalComposeProgramRawBacked
      palette signatureEncoding).run composedInput
    let traceInput : ActualPaletteTraceLastInput palette :=
      ⟨⟨left + 1, composed.val.2⟩, composed.property⟩
    ((actualPalettePartialTraceLastProgram palette
      signatureEncoding).run traceInput).val.2.operatorMatrix =
      Matrix.diagonal (fun assignment =>
        adjacentCurlTable left weight assignment *
          diagonalIdentifyLastTable left table assignment) := by
  classical
  dsimp only
  let wide := actualAdjacentLastCode palette signatureEncoding left
    crossing hactual
  let composedInput : ActualPaletteAnyWidthVerticalInput palette :=
    ⟨⟨left + 2, (diagonal.val, wide.val)⟩,
      ⟨diagonal.property, wide.property⟩⟩
  let composed := (actualPaletteAnyWidthVerticalComposeProgramRawBacked
    palette signatureEncoding).run composedInput
  let traceInput : ActualPaletteTraceLastInput palette :=
    ⟨⟨left + 1, composed.val.2⟩, composed.property⟩
  change ((actualPalettePartialTraceLastProgram palette
    signatureEncoding).run traceInput).val.2.operatorMatrix = _
  change composed.val.2.partialTraceLast.operatorMatrix = _
  ext row column
  have htrace := OrderedGadget.operatorMatrix_partialTraceLast
    (width := left + 1) composed.val.2 row column
  rw [htrace]
  have hcomp := actualPaletteAnyWidthVerticalComposeProgramRawBacked_matrix
    palette signatureEncoding composedInput
  change composed.val.2.operatorMatrix =
    wide.val.operatorMatrix * diagonal.val.operatorMatrix at hcomp
  calc
    (∑ value : Domain d,
        composed.val.2.operatorMatrix
          (Fin.snoc row value) (Fin.snoc column value)) =
        ∑ value : Domain d,
          (wide.val.operatorMatrix * diagonal.val.operatorMatrix)
            (Fin.snoc row value) (Fin.snoc column value) := by
      apply Finset.sum_congr rfl
      intro value _
      exact congrFun (congrFun hcomp _) _
    _ = _ := by
      rw [actualAdjacentLastCode_matrix palette signatureEncoding
        left weight crossing hactual hmatrix, hdiagonal]
      exact adjacentSwap_diagonal_partialTraceLast
        left weight table row column

/-- The supplied inverse curl removes the diagonal crossing weight.
Its own projective scalar is retained exactly. -/
theorem inverseCurl_mul_weightedIdentify
    (left : ℕ)
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (table : (Fin (left + 2) → Domain d) → F)
    (scalar : F) :
    (scalar • Matrix.diagonal
        (fun assignment : Fin (left + 1) → Domain d =>
          (adjacentCurlTable left weight assignment)⁻¹)) *
      Matrix.diagonal (fun assignment =>
        adjacentCurlTable left weight assignment *
          diagonalIdentifyLastTable left table assignment) =
      scalar • Matrix.diagonal
        (diagonalIdentifyLastTable left table) := by
  classical
  rw [smul_mul_assoc, Matrix.diagonal_mul_diagonal]
  have htable :
      (fun assignment : Fin (left + 1) → Domain d =>
        (adjacentCurlTable left weight assignment)⁻¹ *
          (adjacentCurlTable left weight assignment *
            diagonalIdentifyLastTable left table assignment)) =
        diagonalIdentifyLastTable left table := by
    funext assignment
    have hcurl : adjacentCurlTable left weight assignment ≠ 0 :=
      hweight _ _
    simp [hcurl]
  rw [htable]

end SymPlGH.Bridge
