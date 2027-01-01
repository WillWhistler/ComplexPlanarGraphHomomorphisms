module

public import SymPlGH.Problem.PersistentFoldedSubdivisionCoefficients
public import SymPlGH.Problem.Measured.MeasuredFoldedSubdivisionIndex

/-!
# Read current coefficients at a newly measured window

Original sites use the entering live directory. A new contact or
midpoint uses its own numbered suffix within that window and its
allocated address in the existing coefficient archive.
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

variable (prior : FoldedSubdivisionCoefficientIndex) (siteCount : prior.1.2.length = n)
  (words : List ℕ) (word : Dart E → ℕ)
  (old_read : ∀ a, words[(align.rotationDartNumber a).val]? = some (word a))

local notation "request" => M.measuredFoldedSubdivisionWordInput align edges gateNumber words
local notation "out" => persistentFoldedSubdivisionCoefficientIndexProgram.run (prior,(request))

variable (live : V → ℕ)
  (liveRead : ∀ v, prior.1.2[(site v).val]? = some (some (live v)))
  (liveEarlier : ∀ v, live v < prior.1.1.1.length)

end PlanarHom.MultiGraph.SweptSegmentChart.SweptWindowSubdivision
