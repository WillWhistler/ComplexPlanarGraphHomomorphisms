module

public import SymPlGH.Bridge.Group.GroupActualUnaryTailRecord
public import SymPlGH.Bridge.Palette.PalettePositiveNegativePositiveBundle
public import SymPlGH.Bridge.Group.GroupNamedChargedPassageResources
public import SymPlGH.Bridge.PaletteActual.PaletteActualBlockRotation
public import SymPlGH.Bridge.Palette.PaletteBoundaryItemCount
public import SymPlGH.Bridge.Palette.PaletteFourFanHub
public import SymPlGH.Bridge.Palette.PaletteOppositeParallelBundle
/-!
# First physical host passage after an actual left readout

For a positive tensor with at least two physical ports, attach the
left readout to its final port. Rotate that surviving physical tail
across the outer boundary cut; the preceding physical port and the
new cable block are then the final contiguous input block of the
actual mirror charged-passage gate. The gate application is physical
and keeps a nonempty positive prefix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical

variable {G F : Type} [Group G] [Field F] {d : ℕ}

private theorem appendTrue (a b : ℕ) :
    Fin.append (fun _ : Fin a => true)
      (fun _ : Fin b => true) =
        (fun _ : Fin (a+b) => true) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp
  | right j => simp

end SymPlGH.Bridge
