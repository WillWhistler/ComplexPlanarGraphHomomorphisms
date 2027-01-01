module

public import SymPlGH.Bridge.Palette.PaletteBlockRotation
public import SymPlGH.Bridge.Palette.PaletteFormalBoundaryRotateN

/-!
# Physical cyclic exchange of two boundary blocks

Moving the cut through the trailing block is an actual relabelling of
one certified planar gadget. It exchanges two adjacent blocks of
boundary ports and changes the tensor by the explicit finite block
permutation, on both source and target palettes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

namespace PaletteFormalBoundary

variable {K L : Type} [Field K] [Field L] {d m n : ℕ}
variable {palette : Palette K d}

/-- Physically move a trailing block of `n` boundary ports to the
front, preserving the planar gadget and its palette certificate. -/
def rotateBlockSwap
    (left : Fin m → Bool) (right : Fin n → Bool)
    (diagram : PaletteFormalBoundary palette
      (Fin.append left right)) :
    PaletteFormalBoundary palette (Fin.append right left) :=
  ((diagram.rotateN n).castPortCount (Nat.add_comm m n)).relabelColour
    (rotateBoundaryWordN_append_blockSwap m n left right)

/-- Exact source tensor law for physical block exchange. -/
theorem sourceValue_rotateBlockSwap
    (left : Fin m → Bool) (right : Fin n → Bool)
    (diagram : PaletteFormalBoundary palette
      (Fin.append left right))
    (assignment : Fin (n + m) → Domain d) :
    (diagram.rotateBlockSwap left right).sourceValue assignment =
      diagram.sourceValue (assignment ∘ finAddFlip) := by
  rw [rotateBlockSwap, sourceValue_relabelColour,
    sourceValue_castPortCount]
  change (diagram.rotateN n).sourceValue
      (assignment ∘ Fin.cast (Nat.add_comm m n)) = _
  rw [PaletteFormalBoundary.sourceValue_rotateN]
  congr 1
  funext i
  rw [rotateAssignmentN_eq_iterate]
  simp only [Function.comp_apply]
  rw [finRotate_iterate_blockFlip m n]
  rfl

end PaletteFormalBoundary

end SymPlGH.Bridge
