module

public import SymPlGH.Bridge.Palette.PaletteHubFanAttach
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleDelta

/-!
# Exact value of one fan-to-hub attachment

The two cyclic boundary rotations move the old exterior block and the
new fan block next to each other. Before the hub bundle is closed, the
tensor is the product of the old partial-star tensor and the new fan
tensor on the three explicit blocks: old exterior, new fan, hub.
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
