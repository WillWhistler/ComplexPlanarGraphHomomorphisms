module

public import SymPlGH.Bridge.Group.GroupActualAnnularTwoTailMerge
public import SymPlGH.Bridge.Palette.PaletteMixedBoundarySwapAdjacent
public import SymPlGH.Bridge.PaletteActual.PaletteActualSwapPermutationRoute

/-!
# One actual host crossing beside an annular physical tail

The final port is the physical tail. An actual unit self-swap exchanges
one selected adjacent pair among the host ports. The physical tail
remains at the final port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

/-- Attach one supplied actual unit self-swap to adjacent host ports.
The right suffix includes the physical tail, so the planar
predecessor condition is automatic. -/
def actualAnnularHostAdjacentSwap
    {palette : Palette F d} (left right : ℕ)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin ((left+2)+(right+1)) => true))
    (swap : ActualMixedUnitSwap palette true) :
    PaletteFormalBoundary palette
      (fun _ : Fin ((left+2)+(right+1)) => true) :=
  host.swapAdjacentMixed (by omega : 0 < left+(right+1))
    true swap (by rfl) (by rfl)

/-- The crossing is exactly the adjacent transposition of the chosen
host coordinates, with coefficient one. -/
theorem actualAnnularHostAdjacentSwap_value
    {palette : Palette F d} (left right : ℕ)
    (host : PaletteFormalBoundary palette
      (fun _ : Fin ((left+2)+(right+1)) => true))
    (swap : ActualMixedUnitSwap palette true)
    (assignment : Fin ((left+2)+(right+1)) → Domain d) :
    (actualAnnularHostAdjacentSwap left right host swap).sourceValue
        assignment =
      host.sourceValue
        (adjacentSwapAssignment left (right+1) assignment) :=
  host.sourceValue_swapAdjacentMixed
    (by omega : 0 < left+(right+1)) true swap
    (by rfl) (by rfl) assignment

end SymPlGH.Bridge
