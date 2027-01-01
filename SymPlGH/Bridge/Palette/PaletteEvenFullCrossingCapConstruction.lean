module

public import SymPlGH.Bridge.Palette.PaletteUniformAdjacentSigmaCapValue

/-!
# The actual adjacent-cap network for an even full-crossing point

For `k = 2m+2`, first cap the lower-half pairs with schedule indices
`2m-1,2m-3,...,1` and then the upper-half pairs with indices
`2m-2,2m-4,...,0`. Both passes proceed from right to left, so each
next pair keeps its literal numerical position among the surviving
ports. The output is an actual planar four-boundary palette diagram.

The construction requires a supplied actual binary cap on the shore
opposite the full-crossing host. The exact four-port weighted-swap
value still requires combining the iterated contraction sums with
the fixed-pairing support and the cap-colour calculation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- Reassociate the port count of a homogeneous-shore actual diagram.
Only the type-level count changes. -/
def castUniform
    {palette : Palette F d} {old new : ℕ} (side : Bool)
    (diagram : PaletteFormalBoundary palette
      (fun _ : Fin old => side))
    (hcount : old = new) :
    PaletteFormalBoundary palette
      (fun _ : Fin new => side) :=
  (diagram.castPortCount hcount).relabelColour (by rfl)

end PaletteFormalBoundary
end SymPlGH.Bridge
