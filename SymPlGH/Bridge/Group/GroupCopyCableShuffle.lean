module

public import SymPlGH.Bridge.Group.GroupCopyCableTensorPower
public import SymPlGH.Bridge.Palette.PaletteProjectiveFrame

/-!
# Physical grouping of a componentwise copied cable

The horizontal tensor power has interleaved output. A separately
certified physical route groups its outputs. Both physical resources
retain their known nonzero scalar factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Core

variable {F : Type} [Field F] {d : ℕ}

/-- An actual route from interleaved outputs to the two cable blocks.
The route may have a known nonunit global scalar. -/
structure ActualCableCopyShuffle (palette : Palette F d) (width : ℕ) where
  code : OrderedGadget F d ((width + width) + (width + width))
  actual : code ∈
    (paletteRectangularGadgetClass palette).allowed
      (width + width) (width + width)
  scalar : Fˣ
  table : ∀ row column : Fin (width + width) → Domain d,
    code.rectangularOperatorMatrix row column =
      if row = column ∘ cableCopyOutputShuffle width
      then (scalar : F) else 0

/-- The grouped, physical full-cable copy built by gluing an actual
output route to the interleaved tensor power. -/
def actualGroupedCableCopyCode {width : ℕ} (palette : Palette F d)
    (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width) :
    OrderedGadget F d (width + (width + width)) :=
  (rawCableCopyTensor palette one width).rectangularVerticalCompose
    shuffle.code

/-- The grouped cable copy code is an actual palette code. -/
theorem actualGroupedCableCopyCode_actual {width : ℕ}
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width) :
    actualGroupedCableCopyCode palette one shuffle ∈
      (paletteRectangularGadgetClass palette).allowed
        width (width + width) :=
  (paletteRectangularGadgetClass palette).compose_mem
    (rawCableCopyTensor_actual palette one width) shuffle.actual

/-- The complete grouped copy has the exact known product scalar;
no normalization of physical gadgets is assumed. -/
theorem actualGroupedCableCopyCode_matrix {width : ℕ}
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width)
    (row : Fin (width + width) → Domain d)
    (column : Fin width → Domain d) :
    (actualGroupedCableCopyCode palette one shuffle).rectangularOperatorMatrix
        row column =
      if row = Fin.append column column
      then (shuffle.scalar : F) * (one.scalar : F) ^ width else 0 := by
  classical
  rw [actualGroupedCableCopyCode,
    OrderedGadget.rectangularOperatorMatrix_rectangularVerticalCompose,
    Matrix.mul_apply]
  rw [Fintype.sum_eq_single (interleavedCableCopyRow width column)]
  · rw [shuffle.table, rawCableCopyTensor_matrix]
    simp only [interleavedCableCopyRow_comp_shuffle, ↓reduceIte]
    by_cases h : row = Fin.append column column <;> simp [h]
  · intro middle hne
    rw [rawCableCopyTensor_matrix]
    simp [hne]

/-- Structural size is bounded by the two real gadget resources. -/
theorem actualGroupedCableCopyCode_itemCount_le {width : ℕ}
    (palette : Palette F d) (one : ActualOneStrandCopy palette)
    (shuffle : ActualCableCopyShuffle palette width) :
    (actualGroupedCableCopyCode palette one shuffle).itemCount ≤
      width * one.code.itemCount + shuffle.code.itemCount := by
  have h := OrderedGadget.itemCount_rectangularVerticalCompose_add_three_mul_le
    (rawCableCopyTensor palette one width) shuffle.code
  rw [rawCableCopyTensor_itemCount] at h
  change ((rawCableCopyTensor palette one width).rectangularVerticalCompose
    shuffle.code).itemCount ≤ _
  omega

end SymPlGH.Bridge
