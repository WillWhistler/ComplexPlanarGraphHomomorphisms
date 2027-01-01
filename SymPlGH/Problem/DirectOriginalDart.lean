module

public import PlanarHom.FisherTrianglePermutation
public import PlanarHom.PlanarityLRRealizationGermPieces

/-!
# Use the specified direction of an original edge occurrence

Only the chosen directed occurrence determines the time reversal.
Its endpoint and backward germ are unchanged as physical data.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open unitInterval Kasteleyn

variable {V E : Type} [DecidableEq E] {G : MultiGraph V E}

def flipAtDart (a : Dart E) (f : E) : Bool := decide (f = a.1) && !a.2

/-- Give the old edge occurrence the direction of its selected dart. -/
def withForwardDart (G : MultiGraph V E) (a : Dart E) : MultiGraph V E where
  src f := if flipAtDart a f then G.dst f else G.src f
  dst f := if flipAtDart a f then G.src f else G.dst f

namespace PlaneDrawing

open Set Kasteleyn PlanarityLRRealization

variable (D : PlaneDrawing G) (a : Dart E)

/-- Re-read the same drawing along the chosen forward dart. -/
def withForwardDart : PlaneDrawing (G.withForwardDart a) :=
  D.reorient (flipAtDart a) (fun _ => rfl) (fun _ => rfl)

end PlaneDrawing
end PlanarHom.MultiGraph
