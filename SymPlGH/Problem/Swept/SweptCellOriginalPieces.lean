module

public import SymPlGH.Problem.Swept.SweptProperArcPhysicalGate
public import PlanarHom.PlaneDrawingSelectedSubgraphGeometry

/-!
# The original pieces in a swept disk cell

Open edges have already been cut at intersections with the physical
rim or a proper arc. A single midpoint test then selects the complete
open piece on its actual curve. An identity inserted strictly inside
that piece separates its two original end occurrences.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

namespace PlaneDrawing

variable {V E : Type} {G : MultiGraph V E} (D : PlaneDrawing G)

/-- If its open part is already split at all rim contacts, an
original edge stays on the side containing its midpoint. -/
theorem originalOpenPiece_sameSide {region : Set Plane} (closed : IsClosed region) (e : E)
    (clear : ∀ t, Inside t → D.curve e t ∉ frontier region) :
    (D.curve e half ∈ interior region ∧ ∀ t, Inside t → D.curve e t ∈ interior region) ∨
      (D.curve e half ∉ region ∧ ∀ t, Inside t → D.curve e t ∉ region) := by
  let trace := D.curve e '' Ioo (0 : I) 1
  have connected : IsPreconnected trace := isPreconnected_Ioo.image _ (D.curve e).continuous.continuousOn
  have cover : trace ⊆ interior region ∪ regionᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases here : D.curve e t ∈ region
    · left
      by_contra off
      exact clear t ht ⟨subset_closure here,off⟩
    · exact Or.inr here
  have apart : Disjoint (interior region) regionᶜ :=
    disjoint_left.mpr (fun _ h off => off (interior_subset h))
  have midpoint : D.curve e half ∈ trace := ⟨half,half_inside,rfl⟩
  exact (connected.subset_or_subset isOpen_interior closed.isOpen_compl apart cover).imp
    (fun h => ⟨h midpoint,fun t ht => h ⟨t,ht,rfl⟩⟩)
    (fun h => ⟨h midpoint,fun t ht => h ⟨t,ht,rfl⟩⟩)

/-- The endpoints of a kept original piece are in the closed cell. -/
theorem originalPiece_range_subset {region : Set Plane} (closed : IsClosed region) (e : E)
    (inside : ∀ t, Inside t → D.curve e t ∈ region) : range (D.curve e) ⊆ region := by
  rintro _ ⟨t,rfl⟩
  have approach : t ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨bot_le,le_top⟩
  have same : D.curve e '' Ioo (0 : I) 1 ⊆ region := by
    rintro _ ⟨s,hs,rfl⟩
    exact inside s hs
  exact closed.closure_subset (closure_mono same
    (image_closure_subset_closure_image (D.curve e).continuous ⟨t,approach,rfl⟩))

/-- Reuse the original two half-curves and their original endpoint
names. A rim-to-rim piece has one interior midpoint, so the two
exposed darts remain distinct even if their endpoints coincide. -/
def sweptRegionBody (C : Plane ≃ₜ Plane) : SelectedSubgraph G.subdivide where
  vertices := {v | D.subdivide.point v ∈ interior (homeomorphicClosedDisk C)}
  edges := {e | D.subdivide.point (G.subdivide.src e) ∈ interior (homeomorphicClosedDisk C) ∧
    D.subdivide.point (G.subdivide.dst e) ∈ interior (homeomorphicClosedDisk C)}
  source_mem _ h := h.1
  target_mem _ h := h.2

/-- An old vertex lies in the swept body exactly when it is drawn inside the cell. -/
@[simp] theorem sweptRegionBody_oldVertex (C : Plane ≃ₜ Plane) (v : V) :
    Sum.inl v ∈ (D.sweptRegionBody C).vertices ↔ D.point v ∈ interior (homeomorphicClosedDisk C) :=
  Iff.rfl

/-- The midpoint of edge `e` belongs to the swept region body exactly when it lies in the interior
    of the disk. -/
@[simp] theorem sweptRegionBody_midpoint (C : Plane ≃ₜ Plane) (e : E) :
    Sum.inr e ∈ (D.sweptRegionBody C).vertices ↔ D.curve e half ∈ interior (homeomorphicClosedDisk C) :=
  Iff.rfl

end PlaneDrawing

end PlanarHom.MultiGraph
