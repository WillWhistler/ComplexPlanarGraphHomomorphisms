module

public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundleDelta
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
/-!
# Bend the final negative cable through a positive coordinate cup

The physical opposite-shore bundle join turns the last negative cable
into a positive cable. A unit coordinate cup preserves the host value
on every constant cable state and kills nonconstant output states.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F] {d : ℕ}

/-- Bend the last negative cable of a host through a positive coordinate cup. -/
def bendLastNegativeCableWithCup
    (palette : Palette F d) (a N : ℕ) (ha : 0 < a)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin (a+N) => false))
    (cup : PaletteFormalBoundary palette
      (fun _ : Fin (N+N) => true)) :
    PaletteFormalBoundary palette (oppositeParallelWord a N) :=
  joinNegativePositiveBundle palette a N N ha host cup

end SymPlGH.Bridge
