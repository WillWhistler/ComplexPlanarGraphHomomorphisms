module

public import SymPlGH.Problem.Swept.SweptCellOriginalPieces

/-!
# The literal original graph in the closed swept window

The window keeps every original interior piece, including a piece
with both ends on the cut. All of its original vertex and edge
names and complete forward curves remain available.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G) (W : Plane ≃ₜ Plane)

/-- The vertices drawn in the closed window disk. -/
abbrev SweptWindowVertex := {v : V // D.point v ∈ homeomorphicClosedDisk W}
/-- The edges whose midpoint lies in the interior of the window disk. -/
abbrev SweptWindowEdge := {e : E // D.curve e half ∈ interior (homeomorphicClosedDisk W)}

variable (clear : ∀ e t, Inside t → D.curve e t ∉ frontier (homeomorphicClosedDisk W))

include clear in
/-- Every point of a kept piece lies in the closed window, and
all original open edge points lie in its interior. -/
theorem sweptWindowEdge_inside (e : D.SweptWindowEdge W) (t : I) (ht : Inside t) :
    D.curve e.val t ∈ interior (homeomorphicClosedDisk W) :=
  ((D.originalOpenPiece_sameSide (homeomorphicClosedDisk_isCompact W).isClosed e.val
    (clear e.val)).resolve_right (fun h => h.1 (interior_subset e.prop))).2 t ht

include clear in
/-- Every window edge lies in the closed window disk. -/
theorem sweptWindowEdge_closed (e : D.SweptWindowEdge W) (t : I) :
    D.curve e.val t ∈ homeomorphicClosedDisk W :=
  D.originalPiece_range_subset (homeomorphicClosedDisk_isCompact W).isClosed e.val
    (fun s hs => interior_subset (D.sweptWindowEdge_inside W clear e s hs)) (mem_range_self t)

/-- Retain exactly the original subgraph lying in the closed window,
with the boundary vertices still carrying their old coordinates. -/
def sweptWindowGraph : MultiGraph (D.SweptWindowVertex W) (D.SweptWindowEdge W) where
  src e := ⟨G.src e.val,D.curve_zero e.val ▸ D.sweptWindowEdge_closed W clear e 0⟩
  dst e := ⟨G.dst e.val,D.curve_one e.val ▸ D.sweptWindowEdge_closed W clear e 1⟩

/-- The plane drawing of the original graph restricted to the window. -/
def sweptWindowDrawing : PlaneDrawing (D.sweptWindowGraph W clear) where
  point v := D.point v.val
  point_injective _ _ same := Subtype.ext (D.point_injective same)
  curve e := D.curve e.val
  curve_zero e := D.curve_zero e.val
  curve_one e := D.curve_one e.val
  interior_injective e f s t hs ht same := by
    obtain ⟨edge,time⟩ := D.interior_injective e.val f.val s t hs ht same
    exact ⟨Subtype.ext edge,time⟩
  interior_avoids e t ht v same := D.interior_avoids e.val t ht v.val same

end PlanarHom.MultiGraph.PlaneDrawing
