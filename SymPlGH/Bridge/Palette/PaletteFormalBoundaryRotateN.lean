module

public import SymPlGH.Bridge.Palette.PaletteVisibleRotationIterate

/-!
# Value laws for iterated physical rotation

The physical rotation preserves the palette certificate. This
module records its exact tensor permutation on both source and
reinterpreted target values.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram

namespace PaletteFormalBoundary

variable {K L : Type} [Field K] [Field L] {n d : ℕ}
variable {palette : Palette K d} {word : Fin n → Bool}

/-- Source evaluation commutes with every number of physical boundary
rotations. -/
theorem sourceValue_rotateN_linear_iterate
    (diagram : PaletteFormalBoundary palette word) (steps : ℕ) :
    (diagram.rotateN steps).sourceValue =
      ((fun tensor => rotateBoundaryTensorLinear
        (F := K) (d := d) n tensor)^[steps])
          diagram.sourceValue := by
  induction steps generalizing word with
  | zero => rfl
  | succ steps ih =>
      conv_rhs => rw [Function.iterate_succ_apply]
      calc
        (diagram.rotateN (steps + 1)).sourceValue =
            ((diagram.rotate).rotateN steps).sourceValue :=
          congrArg PaletteFormalBoundary.sourceValue
            (rotateN_succ steps diagram)
        _ = ((fun tensor => rotateBoundaryTensorLinear
              (F := K) (d := d) n tensor)^[steps])
              (diagram.rotate.sourceValue) := ih diagram.rotate
        _ = ((fun tensor => rotateBoundaryTensorLinear
              (F := K) (d := d) n tensor)^[steps])
              ((rotateBoundaryTensorLinear
                (F := K) (d := d) n) diagram.sourceValue) := by
          rw [sourceValue_rotate]

end PaletteFormalBoundary

end SymPlGH.Bridge
