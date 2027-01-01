module

public import SymPlGH.Problem.Swept.SweptTrimmedBodyProjection
public import SymPlGH.Problem.Placed.PlacedBodyComponentRead

/-!
# The original components of the trimmed swept drawing

A trimmed lead adds a terminal to one old component. It cannot
join two components at a rim contact. The old internal half-edges
still lift to the trimmed drawing with the same directed endpoints.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn SymPlGH.Source Relation

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))
  (row : D.SweptWindowRimRow W)

local notation "augmented" => D.sweptWindowAugmentedDrawing W clear row
local notation "rim" => SelectedSubgraph.edges (D.sweptWindowRim W clear row)
local notation "trimmedGraph" => PlaneDrawing.sweptTrimmedGraph augmented W rim
local notation "oldBody" => D.sweptRegionBody W
local notation "oldRim" => frontier (homeomorphicClosedDisk W)

/-- Components use the actual selected half-edges before clipping. -/
def sweptRegionComponentSetoid : Setoid (V ⊕ E) :=
  EqvGen.setoid (NamedEdgeStep G.subdivide.src G.subdivide.dst (oldBody).edges)

/-- The components of the trimmed swept drawing, as classes of vertices and edges. -/
abbrev SweptRegionLabel := Quotient (D.sweptRegionComponentSetoid W)

/-- The component of a vertex or edge of the trimmed drawing. -/
def sweptRegionLabel (v : V ⊕ E) : D.SweptRegionLabel W :=
  Quotient.mk _ v

end PlanarHom.MultiGraph.PlaneDrawing
