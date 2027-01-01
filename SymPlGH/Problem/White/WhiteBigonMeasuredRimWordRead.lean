module

public import SymPlGH.Problem.White.WhiteBigonMeasuredWordDirectory
public import SymPlGH.Problem.White.WhiteBigonNumberedRimBanks
public import SymPlGH.Problem.Swept.SweptPaidCapContour
public import SymPlGH.Problem.White.WhiteBigonWordsAtMeasuredRim

/-!
# Read the two grouped banks from the emitted cut and word rows

The entire subdivision uses the original wire handles. The bank
reader consumes its paid mate and word columns at the numbered
contacts of the original two rim arcs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Complexity.Structured
open SymPlGH.NativeOwner SymPlGH.Algorithm.Pfaffian Set PlaneDrawing Kasteleyn PlanarityLRRealization

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {H W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart H (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart H boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)
  [Finite V] [DecidableEq (Dart E)] [DecidableEq (Dart M.cuts.Piece)]
  {rim : (M.cuts.drawing D).SweptSharedComponentRim W M.clear M.rimRow}
  (banks : SweptSharedComponentRim.NumberedBanks rim)

local notation "Port" => PlaneDrawing.SweptCutPort (OrderedEdgeCuts.drawing (SweptWindowSubdivision.cuts M) D) W
local notation "contact" => (SweptSharedComponentRim.contactDart : Port → Dart M.cuts.Piece)
local notation "cur" => numberedCutMap M align edges
local notation "flag" => Fin.val ∘ EdgeOccurrenceAlignment.rotationDartNumber (numberedCutAlignment M align edges)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
