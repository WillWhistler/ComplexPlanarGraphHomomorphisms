module

public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteLastCableCoordinateBend
public import SymPlGH.Bridge.Palette.PaletteMixedLastCableCoordinateBend

/-!
# Physical bends of the two charged-passage raw boundaries

The right raw word is ordered as input host, physical output, output
host, physical input. Moving the final physical input across the cut
makes the output host the last negative cable. The mirror raw word is
ordered as input host, physical input, output host, physical output,
so its physical output is bent first. Both constructions use actual
adjacent planar bundle closures.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The bend of the left charged-passage raw boundary through a coordinate cup. -/
def bendLeftChargedRaw
    (palette : Palette F d) (N : ℕ)
    (raw : PaletteFormalBoundary palette
      (fun _ : Fin ((N+N)+2) => false))
    (coordinateCup : PaletteFormalBoundary palette
      (fun _ : Fin (N+N) => true))
    (inverseCup : PaletteFormalBoundary palette
      (fun _ : Fin (1+1) => true)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord (N+1) (N+1)) :=
  let first := bendLastNegativeCableWithCup palette
    ((N+1)+N) 1 (by omega)
      (raw.castPortCount
        (show (N+N)+2 = ((N+1)+N)+1 by omega))
      inverseCup
  bendLastNegativeCableOfMixed palette (N+1) 1 N
    (by omega) first coordinateCup

end SymPlGH.Bridge
