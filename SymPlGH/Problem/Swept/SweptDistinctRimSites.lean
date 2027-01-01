module

public import SymPlGH.Problem.Swept.SweptNumberedCutPorts
public import SymPlGH.Problem.White.WhiteBigonAttachedCutLeads
public import SymPlGH.Problem.OrientedCycleDisk
public import SymPlGH.Problem.RedexDiskGluing
public import SymPlGH.Problem.Swept.SweptCellOriginalPieces
public import SymPlGH.Problem.ClosedDiskFamilies
public import SymPlGH.Problem.Swept.SweptOrderedCrossings
public import SymPlGH.Problem.CommonArcContactDrawing
public import PlanarHom.PlanarityLRRealizationGermPieces
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
/-!
# Distinct rim slots from the original inward arms

At an emitted degree-two contact, the two outward flags are the
two recorded old arms. A reading with at most one of them inside
has a single cut port at that site.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set unitInterval PlaneDrawing Kasteleyn

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)

local notation "cutDrawing" => M.cuts.drawing D
local notation "cutGraph" => M.cuts.graph G
local notation "Port" => PlaneDrawing.SweptCutPort cutDrawing W
local notation "rim" => frontier (homeomorphicClosedDisk W)
local notation "room" => interior (homeomorphicClosedDisk W)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
