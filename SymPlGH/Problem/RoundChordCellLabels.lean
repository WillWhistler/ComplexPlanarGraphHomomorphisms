module

public import SymPlGH.Problem.Swept.SweptChordCells

/-!
# Label the cells of a measured chord window by their sides

Two open sites belong to one cell exactly when they lie on the
same strict side of every original chord. This also applies to the
empty chord family.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval Polygonal RadialPottsAssemblyGeometry

variable {A : Type*} (H : Plane ≃ₜ Plane) (p q : A → Plane)

/-- The open part of the window away from the original proper arcs. -/
def roundChordCells : Set Plane :=
  interior (homeomorphicClosedDisk H) \ ⋃ i, range (roundDiskChord H (p i) (q i))

/-- Each coordinate uses the original directed endpoints of a chord. -/
def roundChordCellLabel (x : Plane) : A → Bool :=
  fun i => decide (0 < roundChordSide H (p i) (q i) x)

end PlanarHom.MultiGraph
