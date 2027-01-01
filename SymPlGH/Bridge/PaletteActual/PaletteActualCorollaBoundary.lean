module

public import SymPlGH.Bridge.AdjacentSigmaCapReindex
public import SymPlGH.Source.EvenFullCrossingCapSchedule
/-!
# A selected palette signature as an actual one-vertex boundary

The palette's own radial corolla is a planar actual boundary diagram.
Its exposed boundary shore is opposite its unique vertex shore, and
its value is exactly the selected source signature table. This is a
convenient concrete host resource for cap constructions.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget

variable {F : Type} [Field F] {d : ℕ}

namespace PaletteFormalBoundary

/-- The actual radial one-vertex diagram of one named palette
signature. Every exposed boundary port lies opposite the vertex. -/
def paletteCorollaBoundary
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    PaletteFormalBoundary palette
      (fun _ : Fin ((paletteSide palette side).get index).arity => !side) where
  gadget := LabelledCode.decodedOrderedGadgetDependent
    (paletteCorolla palette side index)
    (paletteCorolla_wellFormed palette side index)
    (closedPaletteSignature palette)
  planar := by
    exact paletteCorolla_isComponentwiseOuterPlane palette side index
  cert := PaletteFlagGadget.corolla palette side index
  word := by
    funext port
    rfl

/-- A palette corolla exposes its chosen source table without a
scalar factor or port permutation. -/
theorem paletteCorollaBoundary_sourceValue
    (palette : Palette F d) (side : Bool)
    (index : Fin (paletteSide palette side).length) :
    (paletteCorollaBoundary palette side index).sourceValue =
      ((paletteSide palette side).get index).table := by
  funext assignment
  exact paletteCorolla_orderedGadget_evaluate
    palette side index assignment

end PaletteFormalBoundary
end SymPlGH.Bridge
