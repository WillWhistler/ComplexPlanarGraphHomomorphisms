module

public import SymPlGH.Bridge.Palette.PaletteMixedLastCableCoordinateBend
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleDelta

/-!
# Value of the mixed-boundary coordinate-cup bend

The two physical boundary rotations place the negative cable, the
coordinate cup and the old positive suffix in that order. The final
adjacent bundle join is the exact finite contraction of their tensor.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {F : Type} [Field F] {d : ℕ}

private theorem append_comp_finAddFlip
    {α : Type} {m n : ℕ}
    (first : Fin m → α) (second : Fin n → α) :
    (Fin.append first second) ∘ finAddFlip =
      Fin.append second first := by
  funext i
  cases i using Fin.addCases with
  | left j =>
      rw [Function.comp_apply, finAddFlip_apply_castAdd,
        Fin.append_right, Fin.append_left]
  | right j =>
      rw [Function.comp_apply, finAddFlip_apply_natAdd,
        Fin.append_left, Fin.append_right]

end SymPlGH.Bridge
