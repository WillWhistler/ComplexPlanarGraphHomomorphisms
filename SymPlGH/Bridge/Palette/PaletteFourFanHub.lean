module

public import SymPlGH.Bridge.Palette.PaletteHubFanAttach

/-!
# Four ordered fans around a copy hub

The hub has four consecutive positive port bundles. Four negative
fans are attached in exterior cyclic order. All fan-to-hub wires are
physical adjacent closures, so the resulting four-block boundary has
a certified outer-plane gadget. This module records the geometry;
the group-product value equation is proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The all-positive word of length `0 + r` is the opposite-parallel word with no first bundle. -/
theorem hub_as_initial_word (r : ℕ) :
    (fun _ : Fin (0+r) => true) =
      oppositeParallelWord 0 r := by
  funext i
  simp [oppositeParallelWord]

end SymPlGH.Bridge
