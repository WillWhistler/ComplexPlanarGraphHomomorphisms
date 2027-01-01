module

public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthAdjacentWordCapped
public import SymPlGH.Diagram.OrderedGadgetScalar
/-!
# Canonical source-paid adjacent code from one local crossing

For each finite cable position, the uniform identity/crossing placement
machine returns a complete actual fixed-palette gadget. Its checked width
is retyped to `n+1`; the source contains only the two-wire crossing code
and the unary cable dimensions used by the machine.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- The standard actual two-wire crossing carries its complete code. -/
def actualTwoWireCrossingAsAnyWidth
    {palette : Palette F d}
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    ActualPaletteAnyWidthOperator palette :=
  ⟨⟨2, crossing⟩, hactual⟩

theorem adjacentPosition_width_eq
    (n : ℕ) (index : Fin n) :
    (index.val + 2) + (n - (index.val + 1)) = n + 1 := by
  have := index.isLt
  omega

/-- Retype a checked-width actual operator along an equality of its
encoded width, preserving the full physical gadget and actualness. -/
def ActualPaletteAnyWidthOperator.retype
    {palette : Palette F d}
    (operator : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (hwidth : operator.val.1 = width) :
    ActualPaletteFixedWidthOperator palette width := by
  rcases operator with ⟨⟨actualWidth, gadget⟩, hactual⟩
  change actualWidth = width at hwidth
  cases hwidth
  exact ⟨gadget, hactual⟩

/-- Retyping an operator keeps its item count. -/
theorem ActualPaletteAnyWidthOperator.retype_itemCount
    {palette : Palette F d}
    (operator : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (hwidth : operator.val.1 = width) :
    (ActualPaletteAnyWidthOperator.retype operator hwidth).val.itemCount =
      operator.val.2.itemCount := by
  rcases operator with ⟨⟨actualWidth, gadget⟩, hactual⟩
  change actualWidth = width at hwidth
  cases hwidth
  rfl

private theorem ActualPaletteAnyWidthOperator.retype_operatorMatrix_heq
    {palette : Palette F d}
    (operator : ActualPaletteAnyWidthOperator palette)
    {width : ℕ} (hwidth : operator.val.1 = width) :
    HEq
      (ActualPaletteAnyWidthOperator.retype operator hwidth).val.operatorMatrix
      operator.val.2.operatorMatrix := by
  rcases operator with ⟨⟨actualWidth, gadget⟩, hactual⟩
  change actualWidth = width at hwidth
  cases hwidth
  rfl

private theorem AdjacentCableSlot.matrix_heq
    {width : ℕ} (slot : AdjacentCableSlot width)
    (weight : Domain d → Domain d → F) :
    HEq (slot.matrix weight)
      (adjacentWeightedSwapMatrix slot.left slot.right weight) := by
  cases slot with
  | mk left right hwidth =>
      cases hwidth
      rfl

/-- The particular complete actual generator code placed by the
standard TM2 at a supplied adjacent position. -/
noncomputable def actualAdjacentCanonicalCode
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2) :
    ActualPaletteFixedWidthOperator palette (n + 1) := by
  let output :=
    (actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run
        ((index.val, n - (index.val + 1)),
          actualTwoWireCrossingAsAnyWidth crossing hactual)
  have hwidth : output.val.1 = n + 1 := by
    have hrun := actualPaletteAdjacentGeneratorProgramRawBacked_run_val
      palette signatureEncoding index.val (n - (index.val + 1))
        (actualTwoWireCrossingAsAnyWidth crossing hactual)
    have hvalue := congrArg Sigma.fst hrun
    exact hvalue.trans (adjacentPosition_width_eq n index)
  exact ActualPaletteAnyWidthOperator.retype output hwidth

/-- The generated code has an input-paid linear structural budget. -/
theorem actualAdjacentCanonicalCode_itemCount_le
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n localBudget : ℕ) (index : Fin n)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hlocal : crossing.itemCount ≤ localBudget) :
    (actualAdjacentCanonicalCode palette signatureEncoding n index
      crossing hactual).val.itemCount ≤
        4 * (n + 1) + localBudget := by
  unfold actualAdjacentCanonicalCode
  have hsource :=
    actualPaletteAdjacentGeneratorProgramRawBacked_itemCount_le
      palette signatureEncoding index.val (n - (index.val + 1))
      localBudget (actualTwoWireCrossingAsAnyWidth crossing hactual)
      hlocal
  simpa [ActualPaletteAnyWidthOperator.retype_itemCount,
    adjacentPosition_width_eq n index] using hsource

/-- Its matrix is exactly the local weighted crossing at that adjacent
position, with the retyped boundary coordinates accounted for. -/
theorem actualAdjacentCanonicalCode_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ) (index : Fin n)
    (weight : Domain d → Domain d → F)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight) :
    (actualAdjacentCanonicalCode palette signatureEncoding n index
      crossing hactual).val.operatorMatrix =
        (adjacentSlotOfFin n index).matrix weight := by
  let output :=
    (actualPaletteAdjacentGeneratorProgramRawBacked palette
      signatureEncoding).run
        ((index.val, n - (index.val + 1)),
          actualTwoWireCrossingAsAnyWidth crossing hactual)
  have hsource := actualPaletteAdjacentGeneratorProgramRawBacked_matrix
    palette signatureEncoding index.val (n - (index.val + 1))
    weight crossing hactual hmatrix
  have hwidth : output.val.1 = n + 1 := by
    exact hsource.1.trans (adjacentPosition_width_eq n index)
  have hvalue : output.val.2.operatorMatrix =
      adjacentWeightedSwapMatrix index.val
        (n - (index.val + 1)) weight := hsource.2
  have hret : HEq
      (actualAdjacentCanonicalCode palette signatureEncoding n index
        crossing hactual).val.operatorMatrix
      output.val.2.operatorMatrix := by
    unfold actualAdjacentCanonicalCode
    exact ActualPaletteAnyWidthOperator.retype_operatorMatrix_heq
      output hwidth
  have hslot : HEq
      ((adjacentSlotOfFin n index).matrix weight)
      (adjacentWeightedSwapMatrix index.val
        (n - (index.val + 1)) weight) :=
    AdjacentCableSlot.matrix_heq
      (adjacentSlotOfFin n index) weight
  exact eq_of_heq (hret.trans ((heq_of_eq hvalue).trans hslot.symm))

end SymPlGH.Bridge
