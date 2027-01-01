module

public import SymPlGH.Problem.Measured.MeasuredWhiteBigonGrouping
public import SymPlGH.Problem.CutSubdivisionCouponTable

/-!
# Opposite flags at the same original white-rim lead

The cap points from the old interior towards the rim. The
word address is printed at the rim and points into the cut
piece. Both flags keep the same original wire occurrence.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH.Record PlaneDrawing Kasteleyn PlanarityLRRealization Set
open PlaneDrawing.SweptSharedComponentRim

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {H W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart H (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart H boundary} (M : old.SweptWindowSubdivision gates W)

local notation "Draw" => OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D
local notation "Port" => PlaneDrawing.SweptCutPort Draw W
local notation "contact" => (SweptSharedComponentRim.contactDart : Port → Dart M.cuts.Piece)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
