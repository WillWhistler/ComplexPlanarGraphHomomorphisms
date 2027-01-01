module

public import SymPlGH.Problem.Swept.SweptBodyAtNumberedRim

/-!
# Read the marked old body from the numbered ambient rim

Both body programs take the original site prefix and the same
directed half-edge endpoint rows. At each original site the
measured side row is exactly the inside bit of its point.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.DirectedSimpleCycle

open SymPlGH.Bridge SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH PlaneDrawing Set Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} (c : DirectedSimpleCycle G) (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)
  (rimRead : c.rim D = frontier (homeomorphicClosedDisk W))
  (code : MapCode) (well : code.WellFormed) (number : Dart E ≃ Fin code.dartCount)

end PlanarHom.MultiGraph.DirectedSimpleCycle

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH.Source SymPlGH.Algorithm.Pfaffian SymPlGH PlaneDrawing Set Kasteleyn
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)
  {U F : Type} {H : MultiGraph U F} (rimCycle : DirectedSimpleCycle H)
  (map : MapCode) (number : Dart F ≃ Fin map.dartCount)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "cutDrawing" => M.cuts.drawing D
local notation "oldDrawing" => PlaneDrawing.subdivide cutDrawing
local notation "oldBody" => PlaneDrawing.sweptRegionBody cutDrawing W

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
