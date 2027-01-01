module

public import SymPlGH.Problem.Folded.FoldedSubdivisionCoefficients
public import SymPlGH.Problem.Folded.FoldedSubdivisionWordRows
public import SymPlGH.Problem.Swept.SweptMeasuredBodyIncidenceRows
public import SymPlGH.Problem.Swept.SweptContactFoldRead
public import SymPlGH.Core.GaussianFiniteSigmaWord
/-!
# Read the subdivision recipes at the actual numbered sites

The original coefficient graph contributes the unchanged prefix.
The two suffixes refer to signed cups on the old wires and use
their measured contact and midpoint numbers.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision

open SymPlGH.Record Kasteleyn Set SymPlGH.Source SymPlGH.Source.MapCode

variable {V E B : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {chart W : Plane ≃ₜ Plane} {boundary : B → Set Plane} [Fintype E] [Fintype B]
  {old : SweptSegmentChart chart (fun e : E => range (D.curve e))}
  {gates : SweptSegmentChart chart boundary} (M : old.SweptWindowSubdivision gates W)
  {code : MapCode} {well : code.WellFormed} (align : EdgeOccurrenceAlignment code well G)
  {n : ℕ} (site : V ≃ Fin n) (edges : Fin (Fintype.card E) ≃ E) (gateNumber : B ↪ ℕ)

local notation "Site" => (V ⊕ M.cuts.Cut) ⊕ M.cuts.Piece
local notation "number" => M.oldBodySiteNumber site edges

/-- Use the same original pairing and measured contact frames
which construct the literal numbered cut. -/
def measuredFoldedSubdivisionWordInput (words : List ℕ) : FoldedSubdivisionWordInput :=
  ((code.checkerboardMoveRows.2,words),M.numericWireRows align gateNumber edges)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
