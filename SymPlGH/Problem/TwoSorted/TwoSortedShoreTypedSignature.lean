module

public import PlanarHom.ColoredSeriesComposition
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionOpenCellGeometry

/-!
# Open signatures with oriented shore tables

Each edge reads the rectangular table in its own orientation and vanishes
on the wrong endpoint shores. Series composition sums the shared state
with one junction field. Parallel placement multiplies entrywise.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom

noncomputable section

variable {L R F : Type} [CommSemiring F]

/-- A column-to-row table on the combined colour set, with zero elsewhere. -/
def forwardShoreTable (A : Matrix L R F) : Matrix (L ⊕ R) (L ⊕ R) F
  | .inl y, .inr x => A y x
  | _, _ => 0

namespace ShoreTyped

variable {I J E D : Type} {G : TwoTerminal I E} {H : TwoTerminal J D}
  {a b c : Bool}

/-- Read the same physical rectangular block in the orientation of each
edge. The zero entries enforce the ordered shores. -/
def edgeTables (g : ShoreTyped G a b) (A : Matrix L R F) :
    E → Matrix (L ⊕ R) (L ⊕ R) F :=
  fun e => if g.side (G.src e) then (forwardShoreTable A).transpose
    else forwardShoreTable A

variable [Fintype L] [Fintype R]

end ShoreTyped

end
end SymPlGH.TwoSorted
