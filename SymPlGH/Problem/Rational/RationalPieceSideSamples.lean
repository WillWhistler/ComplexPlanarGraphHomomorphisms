module

public import SymPlGH.Problem.Rational.RationalRimBodySiteSides

/-!
# Side probes at original sites and on retained old pieces

The original sites and the cut contacts keep their exact coordinates.
An artificial degree-two midpoint can use a rational sample of the
open piece for its side test. This leaves the physical cap in place.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open Set SymPlGH PlaneDrawing Kasteleyn SymPlGH.Source
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n m : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  (q : gates.RationalRows) (gatesName : B ↪ ℕ) (order : Fin m ≃ gates.Address)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "cutDrawing" => M.cuts.drawing D
local notation "oldDrawing" => PlaneDrawing.subdivide cutDrawing
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
