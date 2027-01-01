module

public import SymPlGH.Problem.Entrance.EntranceNamedContour

/-!
# Read the original directed incidence colour words

The true half carries the comparison's positive output. The false
half carries the comparison's reversed input at its measured contour.
At an old vertex the respective original source and target constraints
select exactly the fibres of its two incident socket families.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeSourceOneRoster

open PlanarHom MultiGraph PlanarHom.MultiGraph.PlaneDrawing SymPlGH.PlaneDrawing Kasteleyn SymPlGH.TwoSorted.NativeSourceOneRoster.EntranceCompletion

variable {V E X : Type} {G : MultiGraph V E} (width : E × Bool → ℕ)

/-- Reassemble the old vertex's literal sockets from the local
outgoing and incoming incidence words, including both halves of a loop. -/
def entranceOldVertexPins (v : V)
    (out : (e : {e : E // G.src e = v}) → Fin (width (e.val,false)) → X)
    (input : (e : {e : E // G.dst e = v}) → Fin (width (e.val,true)) → X) :
    EntranceSitePort G width (.inl v) → X
  | ⟨⟨(e,false),i⟩,atV⟩ => out ⟨e,atV⟩ i
  | ⟨⟨(e,true),i⟩,atV⟩ => input ⟨e,atV⟩ i

variable {D : PlaneDrawing G.subdivide} (A : ExactRibbonAtlas D) (e : E)
  (row : NumberedRimCapMeasure (A.vertex (Sum.inr e)).rayAligned.chart (outgoingRibbonCap A.strip (Sum.inr e)))

end SymPlGH.TwoSorted.NativeSourceOneRoster
