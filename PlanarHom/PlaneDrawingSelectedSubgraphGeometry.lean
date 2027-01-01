module

public import PlanarHom.PlanarityHalfPlaneCrossing

/-!
# Images and paths of selected plane subgraphs

A selected subgraph records actual edge occurrences and requires both
endpoints of each occurrence to lie in its vertex set. Its image includes
all chosen vertices and the complete curves of its selected edges.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace PlanarHom.MultiGraph

variable {V E : Type*} {G : MultiGraph V E}

structure SelectedSubgraph (G : MultiGraph V E) where
  vertices : Set V
  edges : Set E
  source_mem : ∀ e ∈ edges, G.src e ∈ vertices
  target_mem : ∀ e ∈ edges, G.dst e ∈ vertices

namespace SelectedSubgraph

/-- Reachability using the selected edge occurrences, in either direction.
The reflexive constructor keeps the vertex inside the selected subgraph. -/
inductive Reachable (S : SelectedSubgraph G) : V → V → Prop where
  | refl (v : V) (hv : v ∈ S.vertices) : Reachable S v v
  | forward (e : E) (he : e ∈ S.edges) : Reachable S (G.src e) (G.dst e)
  | backward (e : E) (he : e ∈ S.edges) : Reachable S (G.dst e) (G.src e)
  | trans {u v w : V} : Reachable S u v → Reachable S v w → Reachable S u w

end SelectedSubgraph

namespace PlaneDrawing

/-- The literal geometric image of a selected vertex set and its chosen
edge occurrences. -/
def selectedImage (d : PlaneDrawing G) (S : SelectedSubgraph G) : Set Plane :=
  d.point '' S.vertices ∪ ⋃ e ∈ S.edges, Set.range (d.curve e)

theorem point_mem_selectedImage (d : PlaneDrawing G)
    (S : SelectedSubgraph G) {v : V} (hv : v ∈ S.vertices) :
    d.point v ∈ d.selectedImage S :=
  Or.inl ⟨v, hv, rfl⟩

theorem curve_mem_selectedImage (d : PlaneDrawing G)
    (S : SelectedSubgraph G) {e : E} (he : e ∈ S.edges)
    (t : I) : d.curve e t ∈ d.selectedImage S :=
  Or.inr (by simp only [Set.mem_iUnion]; exact ⟨e, ⟨he, ⟨t, rfl⟩⟩⟩)

theorem mem_selectedImage_iff (d : PlaneDrawing G)
    (S : SelectedSubgraph G) (point : Plane) :
    point ∈ d.selectedImage S ↔
      (∃ v ∈ S.vertices, d.point v = point) ∨
      (∃ e ∈ S.edges, ∃ t : I, d.curve e t = point) := by
  simp [selectedImage]

private theorem interval_zero_or_inside_or_one (t : I) :
    t = 0 ∨ Inside t ∨ t = 1 := by
  by_cases hzero : t = 0
  · exact Or.inl hzero
  by_cases hone : t = 1
  · exact Or.inr (Or.inr hone)
  right
  left
  have hzeroReal : (t : ℝ) ≠ 0 := by
    intro h
    exact hzero (Subtype.ext h)
  have honeReal : (t : ℝ) ≠ 1 := by
    intro h
    exact hone (Subtype.ext h)
  change (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1
  exact ⟨lt_of_le_of_ne t.property.1 hzeroReal.symm,
    lt_of_le_of_ne t.property.2 honeReal⟩

/-- An edge curve can meet a drawn vertex only at one of its endpoints. -/
private theorem curve_eq_point_endpoint (d : PlaneDrawing G)
    (e : E) (t : I) (v : V)
    (h : d.curve e t = d.point v) :
    (t = 0 ∧ G.src e = v) ∨ (t = 1 ∧ G.dst e = v) := by
  rcases interval_zero_or_inside_or_one t with hzero | hinside | hone
  · left
    refine ⟨hzero, d.point_injective ?_⟩
    simpa [hzero, d.curve_zero] using h
  · exact False.elim (d.interior_avoids e t hinside v h)
  · right
    refine ⟨hone, d.point_injective ?_⟩
    simpa [hone, d.curve_one] using h

private theorem point_not_mem_selectedImage_of_disjoint
    (d : PlaneDrawing G) (S T : SelectedSubgraph G)
    (hdis : Disjoint S.vertices T.vertices)
    (v : V) (hv : v ∈ S.vertices) :
    d.point v ∉ d.selectedImage T := by
  intro hmem
  have hnot : v ∉ T.vertices := Set.disjoint_left.mp hdis hv
  rcases (d.mem_selectedImage_iff T (d.point v)).mp hmem with
    ⟨w, hw, hpoint⟩ | ⟨e, he, t, hcurve⟩
  · exact hnot ((d.point_injective hpoint) ▸ hw)
  · rcases d.curve_eq_point_endpoint e t v hcurve with
      ⟨_, hsource⟩ | ⟨_, htarget⟩
    · exact hnot (hsource ▸ T.source_mem e he)
    · exact hnot (htarget ▸ T.target_mem e he)

/-- Two selected subgraphs with disjoint vertex sets have disjoint
literal plane images. This uses the interior uniqueness and vertex
avoidance axioms for the actual drawing, so parallel edges and loops
require no separate topological assumptions. -/
theorem disjoint_selectedImage (d : PlaneDrawing G)
    (S T : SelectedSubgraph G)
    (hdis : Disjoint S.vertices T.vertices) :
    Disjoint (d.selectedImage S) (d.selectedImage T) := by
  apply Set.disjoint_left.mpr
  intro point hS hT
  rcases (d.mem_selectedImage_iff S point).mp hS with
    ⟨v, hv, hpoint⟩ | ⟨e, he, t, hcurve⟩
  · exact d.point_not_mem_selectedImage_of_disjoint S T hdis v hv
      (hpoint ▸ hT)
  · rcases interval_zero_or_inside_or_one t with hzero | hinside | hone
    · have hpoint : d.point (G.src e) = point := by
        simpa [hzero, d.curve_zero] using hcurve
      exact d.point_not_mem_selectedImage_of_disjoint S T hdis
        (G.src e) (S.source_mem e he) (hpoint ▸ hT)
    · rcases (d.mem_selectedImage_iff T point).mp hT with
        ⟨v, hv, hpoint⟩ | ⟨f, hf, u, hother⟩
      · exact d.interior_avoids e t hinside v
          (hcurve.trans hpoint.symm)
      · rcases interval_zero_or_inside_or_one u with uzero | uinside | uone
        · have hvertex : d.curve e t = d.point (G.src f) := by
            simpa [uzero, d.curve_zero] using hcurve.trans hother.symm
          exact d.interior_avoids e t hinside (G.src f) hvertex
        · have heq := (d.interior_injective e f t u hinside uinside
            (hcurve.trans hother.symm)).1
          have hnot := Set.disjoint_left.mp hdis (S.source_mem e he)
          exact hnot (heq ▸ T.source_mem f hf)
        · have hvertex : d.curve e t = d.point (G.dst f) := by
            simpa [uone, d.curve_one] using hcurve.trans hother.symm
          exact d.interior_avoids e t hinside (G.dst f) hvertex
    · have hpoint : d.point (G.dst e) = point := by
        simpa [hone, d.curve_one] using hcurve
      exact d.point_not_mem_selectedImage_of_disjoint S T hdis
        (G.dst e) (S.target_mem e he) (hpoint ▸ hT)

/-- A selected edge occurrence gives a path entirely in the selected image. -/
def selectedEdgePath (d : PlaneDrawing G)
    (S : SelectedSubgraph G) (e : E) (_he : e ∈ S.edges) :
    Path (d.point (G.src e)) (d.point (G.dst e)) :=
  ⟨d.curve e, d.curve_zero e, d.curve_one e⟩

theorem selectedEdgePath_range (d : PlaneDrawing G)
    (S : SelectedSubgraph G) (e : E) (he : e ∈ S.edges) :
    Set.range (d.selectedEdgePath S e he) ⊆ d.selectedImage S := by
  rintro point ⟨t, rfl⟩
  exact d.curve_mem_selectedImage S he t

/-- Every selected-edge walk lifts to a continuous path whose whole range
is in the literal selected subgraph image. -/
theorem reachable_selectedPath (d : PlaneDrawing G)
    (S : SelectedSubgraph G) {u v : V}
    (h : S.Reachable u v) :
    ∃ γ : Path (d.point u) (d.point v),
      Set.range γ ⊆ d.selectedImage S := by
  induction h with
  | refl v hv =>
      refine ⟨Path.refl (d.point v), ?_⟩
      simpa using d.point_mem_selectedImage S hv
  | forward e he =>
      exact ⟨d.selectedEdgePath S e he, d.selectedEdgePath_range S e he⟩
  | backward e he =>
      refine ⟨(d.selectedEdgePath S e he).symm, ?_⟩
      simpa only [Path.symm_range] using d.selectedEdgePath_range S e he
  | trans hab hbc ihab ihbc =>
      obtain ⟨α, hα⟩ := ihab
      obtain ⟨β, hβ⟩ := ihbc
      refine ⟨α.trans β, ?_⟩
      rw [Path.trans_range]
      exact Set.union_subset hα hβ

/-- Interleaving x-axis terminals in disjoint selected components are
impossible when both component images lie in the closed upper half-plane.
The selected reachability witnesses can traverse edge occurrences in either
direction, and need not be simple. -/
theorem no_interleaved_selected_components (d : PlaneDrawing G)
    (S T : SelectedSubgraph G)
    (hdis : Disjoint S.vertices T.vertices)
    (hSupper : ∀ p ∈ d.selectedImage S, 0 ≤ p.2)
    (hTupper : ∀ p ∈ d.selectedImage T, 0 ≤ p.2)
    {a b c z : ℝ} (hab : a < b) (hbc : b < c) (hcz : c < z)
    {u₀ u₁ v₀ v₁ : V}
    (hS : S.Reachable u₀ u₁) (hT : T.Reachable v₀ v₁)
    (hu₀ : d.point u₀ = (a, 0)) (hu₁ : d.point u₁ = (c, 0))
    (hv₀ : d.point v₀ = (b, 0)) (hv₁ : d.point v₁ = (z, 0)) : False := by
  obtain ⟨α, hαrange⟩ := d.reachable_selectedPath S hS
  obtain ⟨β, hβrange⟩ := d.reachable_selectedPath T hT
  have hαupper : ∀ t, 0 ≤ (α.toContinuousMap t).2 := by
    intro t
    exact hSupper _ (hαrange ⟨t, rfl⟩)
  have hβupper : ∀ t, 0 ≤ (β.toContinuousMap t).2 := by
    intro t
    exact hTupper _ (hβrange ⟨t, rfl⟩)
  obtain ⟨s, t, hcross⟩ :=
    PlanarHom.PlanarityHalfPlaneCrossing.alternating_plane_paths_intersect
      α.toContinuousMap β.toContinuousMap hab hbc hcz
      (by simpa using α.source.trans hu₀)
      (by simpa using α.target.trans hu₁)
      (by simpa using β.source.trans hv₀)
      (by simpa using β.target.trans hv₁)
      hαupper hβupper
  exact Set.disjoint_left.mp (d.disjoint_selectedImage S T hdis)
    (hαrange ⟨s, rfl⟩) (hcross ▸ hβrange ⟨t, rfl⟩)

end PlaneDrawing
end PlanarHom.MultiGraph
