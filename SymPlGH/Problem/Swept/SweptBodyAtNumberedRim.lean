module

public import SymPlGH.Problem.Numbered.NumberedRimBodyFromSites
public import SymPlGH.Problem.AssembleRoundRim
public import SymPlGH.Problem.Ordered.OrderedCutIncidences
public import SymPlGH.Problem.Numbered.NumberedCycleSideOrder
public import SymPlGH.Problem.Swept.SweptWindowContactPreparation
/-!
# Execute the body schedule at the original numbered rim

The original site prefix is retained when the rim is added to the ambient
drawing. The two halves of each old piece keep those same endpoint IDs.
The resulting component edits restore the actual original cut-port word.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH PlaneDrawing Set Kasteleyn
open scoped Classical

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E)

private abbrev OldSite := (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
private abbrev oldGraph := (M.cuts.graph G).subdivide
private abbrev oldDrawing := (M.cuts.drawing D).subdivide

variable {U F : Type} {H : MultiGraph U F} (rimCycle : DirectedSimpleCycle H)
  (ambient : PlaneDrawing H) (rimRead : rimCycle.rim ambient = frontier (homeomorphicClosedDisk W))
  (map : MapCode) (validMap : map.WellFormed) (number : Dart F ≃ Fin map.dartCount)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
