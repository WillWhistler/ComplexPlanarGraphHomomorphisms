module

public import SymPlGH.Problem.Rooted.RootedTrackExtension

/-!
# A spanning forest of the old occurrence graph

Choose edges from the actual body, retaining their names and drawing.
Parallel occurrences and loops remain distinct, including when they
become edges to close after cutting the forest contour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source

open Relation Set

variable {V E : Type*} (source target : E → V)

end SymPlGH.Source

namespace PlanarHom.MultiGraph.SelectedSubgraph

open Set Relation SymPlGH.Source

variable {V E : Type} {G : MultiGraph V E} (body : SelectedSubgraph G)

private theorem reverse_path {x y : V} (r : body.Reachable x y) : body.Reachable y x := by
  induction r with
  | refl _ live => exact .refl _ live
  | forward _ e => exact .backward _ e
  | backward _ e => exact .forward _ e
  | trans _ _ first second => exact .trans second first

private theorem path_endpoints {x y : V} (p : body.Reachable x y) :
    x ∈ body.vertices ∧ y ∈ body.vertices := by
  induction p with
  | refl _ h => exact ⟨h,h⟩
  | forward e he => exact ⟨body.source_mem e he,body.target_mem e he⟩
  | backward e he => exact ⟨body.target_mem e he,body.source_mem e he⟩
  | trans _ _ h₁ h₂ => exact ⟨h₁.1,h₂.2⟩

/-- Within a body, reachability coincides with connectivity through named edges. -/
theorem reachable_iff_namedEdgeConnected {x y : V} (live : x ∈ body.vertices) :
    body.Reachable x y ↔ NamedEdgeConnected G.src G.dst body.edges x y := by
  constructor
  · intro h
    clear live
    induction h with
    | refl v _ => exact .refl v
    | forward e he => exact .rel _ _ ⟨e,he,rfl,rfl⟩
    | backward e he => exact .symm _ _ (.rel _ _ ⟨e,he,rfl,rfl⟩)
    | trans _ _ first later => exact .trans _ _ _ first later
  · intro h
    have lift {x y} (h : NamedEdgeConnected G.src G.dst body.edges x y) :
        (x ∈ body.vertices → body.Reachable x y) ∧ (y ∈ body.vertices → body.Reachable x y) := by
      induction h with
      | rel _ _ edge =>
        obtain ⟨e,he,rfl,rfl⟩ := edge
        exact ⟨fun _ => .forward e he,fun _ => .forward e he⟩
      | refl v => exact ⟨fun h => .refl v h,fun h => .refl v h⟩
      | symm _ _ _ ih => exact ⟨fun h => body.reverse_path (ih.2 h),fun h => body.reverse_path (ih.1 h)⟩
      | trans _ _ _ _ _ ih₁ ih₂ =>
        exact ⟨fun h => let first := ih₁.1 h; .trans first (ih₂.1 (body.path_endpoints first).2),
          fun h => let later := ih₂.2 h; .trans (ih₁.2 (body.path_endpoints later).1) later⟩
    exact (lift h).1 live

end PlanarHom.MultiGraph.SelectedSubgraph
