module

public import SymPlGH.Problem.Swept.SweptSubdivisionIncidences
public import SymPlGH.Problem.Swept.SweptWindowSeparatedBody

/-!
# The original swept cell prepared for the old-only body

Simultaneous subdivision accounts for every emitted original
contact on this cell. The order on the selected rim then uses
those actual old sites and the original endpoints already there.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart

open Set unitInterval Kasteleyn PlaneDrawing
open scoped BigOperators

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  (old : SweptSegmentChart chart (fun e : E => range (D.curve e)))
  (gates : SweptSegmentChart chart boundary) (W : Plane ≃ₜ Plane)

/-- The cell now has exactly the input drawing of the separated
old body. Its new addresses and linear size use the original
emitted coupon roster. -/
structure SweptWindowSubdivision where
  cuts : OrderedEdgeCuts E
  coupon : cuts.Cut ≃ old.CellSweepContact gates W
  read : ∀ a : cuts.Cut, (coupon a).val.val.1.1 = a.1 ∧
    old.emittedSweepPoint gates (coupon a).val = (cuts.drawing D).point (Sum.inr a)
  clear : ∀ e t, Inside t → (cuts.drawing D).curve e t ∉ frontier (homeomorphicClosedDisk W)
  size : Fintype.card cuts.Piece ≤ Fintype.card E + (old.crossings gates).card
  rimRow : (cuts.drawing D).SweptWindowRimRow W

namespace SweptWindowSubdivision

variable {old gates W} (M : old.SweptWindowSubdivision gates W)

/-- The actual selected rim or chord label at the newly cut old edge. -/
def gate (a : M.cuts.Cut) : B := (M.coupon a).val.val.2.1

end SweptWindowSubdivision
end PlanarHom.MultiGraph.SweptSegmentChart
