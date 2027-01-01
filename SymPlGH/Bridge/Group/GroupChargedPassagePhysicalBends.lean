module

public import SymPlGH.Bridge.Palette.PaletteThreeFanHubClosed
public import SymPlGH.Bridge.Palette.PaletteChargedPassageBends

/-!
# Actual planar charged-passage boundary constructions

Each construction attaches an input-host cap and two product fans to
a positive hub, then uses a coordinate host cup and an inversion cup.
The physical boundary has one input host cable and one physical input
on the negative shore, and the corresponding outputs on the positive
shore. Exact value theorems are stated separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- The left charge gate, capped on the hub. -/
def cappedLeftChargeGate
    (palette : Palette F d) (n R : ℕ)
    (hub : PaletteFormalBoundary palette
      (fun _ : Fin (((0+1)+(R-(n+1)-1))+(n+1)) => true))
    (cap : PaletteFormalBoundary palette
      (fun _ : Fin ((n+1)+(n+1)) => false))
    (fanEast : PaletteFormalBoundary palette
      (fun _ : Fin (2+(R-(n+1)-1)) => false))
    (fanNorth : PaletteFormalBoundary palette
      (fun _ : Fin ((n+1)+1) => false))
    (coordinateCup : PaletteFormalBoundary palette
      (fun _ : Fin ((n+1)+(n+1)) => true))
    (inverseCup : PaletteFormalBoundary palette
      (fun _ : Fin (1+1) => true)) :
    PaletteFormalBoundary palette
      (oppositeParallelWord ((n+1)+1) ((n+1)+1)) :=
  let raw := threeFanHubClosedNegative palette
    (n+1) 2 (n+1) (n+1) (R-(n+1)-1) 1
    (by omega) (by omega) (by omega)
    hub cap fanEast fanNorth
  bendLeftChargedRaw palette (n+1)
    (raw.castPortCount (show
      (((0+(n+1))+2)+(n+1)) =
        ((n+1)+(n+1))+2 by omega))
    coordinateCup inverseCup

end SymPlGH.Bridge
