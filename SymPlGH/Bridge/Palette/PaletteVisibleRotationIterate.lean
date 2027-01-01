module

public import SymPlGH.Bridge.Palette.PaletteVisibleRotation

/-!
# Iterated cyclic rotation of visible palette boundaries

The one-click rotation equivalence composes through every intermediate
typed boundary word. Its action on a marked class is the value of the
correspondingly rotated actual diagram. This moves a fixed actual tensor
past a variable visible class without a swap gadget.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement

variable {F : Type} [Field F] {d n : ℕ}

/-- The colour word after a specified number of one-click cyclic
boundary rotations. -/
def rotateBoundaryWordN (steps : ℕ) (word : Fin n → Bool) :
    Fin n → Bool :=
  match steps with
  | 0 => word
  | steps + 1 => rotateBoundaryWordN steps (rotateBoundaryColour word)

/-- Rotating a word zero times leaves it unchanged. -/
@[simp] theorem rotateBoundaryWordN_zero (word : Fin n → Bool) :
    rotateBoundaryWordN 0 word = word := rfl

/-- Rotating a colour word `steps + 1` times is rotating it once and then `steps` times. -/
@[simp] theorem rotateBoundaryWordN_succ
    (steps : ℕ) (word : Fin n → Bool) :
    rotateBoundaryWordN (steps + 1) word =
      rotateBoundaryWordN steps (rotateBoundaryColour word) := rfl

namespace PaletteFormalBoundary

variable {palette : Palette F d} {word : Fin n → Bool}

/-- Repeat physical cyclic boundary rotation on one actual marked
diagram. -/
def rotateN : (steps : ℕ) → {word : Fin n → Bool} →
    (diagram : PaletteFormalBoundary palette word) →
    PaletteFormalBoundary palette
      (rotateBoundaryWordN steps word)
  | 0, _, diagram => diagram
  | steps + 1, _, diagram => rotateN steps diagram.rotate

/-- Rotating a diagram zero times leaves it unchanged. -/
@[simp] theorem rotateN_zero
    (diagram : PaletteFormalBoundary palette word) :
    diagram.rotateN 0 = diagram := rfl

/-- Rotating a diagram `steps + 1` times is rotating it once and then `steps` times. -/
@[simp] theorem rotateN_succ
    (steps : ℕ)
    (diagram : PaletteFormalBoundary palette word) :
    diagram.rotateN (steps + 1) =
      (diagram.rotate).rotateN steps := rfl

end PaletteFormalBoundary

/-- Every intermediate one-click visible rotation is an equivalence,
so any finite sequence is as well. -/
noncomputable def paletteVisibleRotateN
    (palette : Palette F d) (steps : ℕ)
    (word : Fin n → Bool) :
    evaluatedVisible (formalSourceClosure palette word) ≃ₗ[F]
      evaluatedVisible (formalSourceClosure palette
        (rotateBoundaryWordN steps word)) :=
  match steps with
  | 0 => LinearEquiv.refl F _
  | steps + 1 =>
      (paletteVisibleRotateEquiv palette n word).trans
        (paletteVisibleRotateN palette steps
          (rotateBoundaryColour word))

/-- Rotating a visible class zero times leaves it unchanged. -/
@[simp] theorem paletteVisibleRotateN_zero
    (palette : Palette F d)
    (word : Fin n → Bool)
    (q : evaluatedVisible (formalSourceClosure palette word)) :
    paletteVisibleRotateN palette 0 word q = q := rfl

end SymPlGH.Bridge
