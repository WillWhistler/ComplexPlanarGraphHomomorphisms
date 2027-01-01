module

public import PlanarHom.PlanarPolygonalization

/-!
# Polygonal redrawing that fixes boundary sites

Each edge can keep its own open convex region. The middle corridors
are restricted to these regions, and the straight radial tails stay
inside except at the original vertices. Boundary sites and their
order on a cut remain fixed.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open scoped Convex

namespace PlanarHom.MultiGraph.PlaneDrawing.Trimming.Corridors

variable {V E : Type*} {G : MultiGraph V E} {d : PlaneDrawing G} {r : ℝ} {T : d.Trimming r}

/-- A corridor can be restricted to the component of its intersection
with a prescribed open region containing the entire middle arc. -/
private def restrictOpen (C : T.Corridors) (U : E → Set Plane) (openU : ∀ e, IsOpen (U e))
    (middle : ∀ e, T.middle e ⊆ U e) : T.Corridors := by
  letI : LocallyConnectedSpace Plane :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
      intro x W hW
      obtain ⟨ε, positive, sub⟩ := Metric.mem_nhds_iff.mp hW
      exact ⟨Metric.ball x ε, sub, Metric.isOpen_ball, Metric.mem_ball_self positive,
        (convex_ball x ε).isConnected ⟨x, Metric.mem_ball_self positive⟩⟩)
  let both (e : E) := C.region e ∩ U e
  let region (e : E) := connectedComponentIn (both e) (T.port (e,false))
  have hsub (e : E) : T.middle e ⊆ both e := fun _ h => ⟨C.contains_middle e h, middle e h⟩
  have hcontains (e : E) : T.middle e ⊆ region e :=
    (T.isConnected_middle e).isPreconnected.subset_connectedComponentIn (T.port_mem_middle (e,false)) (hsub e)
  have hin (e : E) : region e ⊆ both e := connectedComponentIn_subset _ _
  exact ⟨region, fun e => ((C.isOpen e).inter (openU e)).connectedComponentIn,
    fun e => isConnected_connectedComponentIn_iff.mpr (hsub e (T.port_mem_middle (e,false))),
    hcontains, fun e f ne => (C.pairwise_disjoint e f ne).mono
      ((hin e).trans inter_subset_left) ((hin f).trans inter_subset_left),
    fun e => (hin e).trans (inter_subset_left.trans (C.avoids_forbidden e))⟩

private theorem restrictOpen_region_subset (C : T.Corridors) (U : E → Set Plane) (openU : ∀ e, IsOpen (U e))
    (middle : ∀ e, T.middle e ⊆ U e) (e : E) :
    (C.restrictOpen U openU middle).region e ⊆ U e :=
  (connectedComponentIn_subset (C.region e ∩ U e) (T.port (e,false))).trans inter_subset_right

private theorem polygonalDrawing_curve_mem_envelope (C : T.Corridors)
    (hr0 : 0 < r) (hr : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v))
    (e : E) (t : I) :
    ((C.polygonalDrawing hr0 hr).drawing.curve e) t ∈ C.edgeEnvelope e := by
  exact (Classical.choose_spec (C.exists_polygonal_edge hr0 hr e)).2 (by
    rw [← Polygonal.Chain.range_strictPath]
    exact ⟨t, rfl⟩)

private theorem radial_mem_open_or_vertex {U : Set Plane} (openU : IsOpen U) (convexU : Convex ℝ U)
    (p : E × Bool) (point : d.point (T.portVertex p) ∈ closure U) (port : T.port p ∈ U)
    {x : Plane} (inTail : x ∈ T.radial p) : x ∈ U ∨ x = d.point (T.portVertex p) := by
  rw [Trimming.radial, segment_eq_image_lineMap] at inTail
  obtain ⟨t,ht,rfl⟩ := inTail
  by_cases zero : t = 0
  · exact Or.inr (zero.symm ▸ AffineMap.lineMap_apply_zero _ _)
  · have positive : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm zero)
    rw [AffineMap.lineMap_apply_module]
    exact Or.inl (interior_subset (convexU.combo_closure_interior_mem_interior point
      (openU.interior_eq.symm ▸ port) (sub_nonneg.mpr ht.2) positive (sub_add_cancel 1 t)))

end PlanarHom.MultiGraph.PlaneDrawing.Trimming.Corridors

namespace PlanarHom.MultiGraph.PlaneDrawing

variable {V E : Type*} [Finite V] [Finite E] {G : MultiGraph V E}

private theorem exists_polygonalDrawing_in_edgeRegions_of_sites (d : PlaneDrawing G) (U : E → Set Plane)
    (openU : ∀ e, IsOpen (U e)) (convexU : ∀ e, Convex ℝ (U e))
    (sources : ∀ e, d.point (G.src e) ∈ closure (U e)) (targets : ∀ e, d.point (G.dst e) ∈ closure (U e))
    (inside : ∀ e t, Inside t → d.curve e t ∈ U e) :
    ∃ p : PolygonalDrawing G, p.drawing.point = d.point ∧
      ∀ e t, Inside t → p.drawing.curve e t ∈ U e := by
  obtain ⟨r,positive,radius⟩ := d.exists_vertex_radius
  let T := d.trimming positive radius
  obtain ⟨C⟩ := T.exists_corridors positive radius
  have middle (e : E) : T.middle e ⊆ U e := by
    rintro _ ⟨t,ht,rfl⟩
    exact inside e t ⟨lt_of_lt_of_le ((T.left_bounds e).1) ht.1,
      lt_of_le_of_lt ht.2 ((T.right_bounds e).2)⟩
  let restricted := C.restrictOpen U openU middle
  let p := restricted.polygonalDrawing positive radius
  have same : p.drawing.point = d.point := rfl
  have vertex (w : E × Bool) : d.point (T.portVertex w) ∈ closure (U w.1) := by
    rcases w with ⟨e,b⟩
    cases b
    · exact sources e
    · exact targets e
  have hport (w : E × Bool) : T.port w ∈ U w.1 := middle w.1 (T.port_mem_middle w)
  have tail (w : E × Bool) {x : Plane} (hit : x ∈ T.radial w) :
      x ∈ U w.1 ∨ x = d.point (T.portVertex w) :=
    Trimming.Corridors.radial_mem_open_or_vertex (openU w.1) (convexU w.1) w (vertex w) (hport w) hit
  refine ⟨p,same,fun e t ht => ?_⟩
  rcases restricted.polygonalDrawing_curve_mem_envelope positive radius e t with (h | h) | h
  · rcases tail (e,false) h with ok | eq
    · exact ok
    · exact (p.drawing.interior_avoids e t ht _ (eq.trans (congrFun same _).symm)).elim
  · exact C.restrictOpen_region_subset U openU middle e h
  · rcases tail (e,true) h with ok | eq
    · exact ok
    · exact (p.drawing.interior_avoids e t ht _ (eq.trans (congrFun same _).symm)).elim

/-- Keep every vertex fixed and polygonalize all edges inside the
same upper half-plane, with strict inequality on edge interiors. -/
theorem exists_polygonalDrawing_upperHalfPlane (d : PlaneDrawing G)
    (point : ∀ v, 0 ≤ (d.point v).2) (inside : ∀ e t, Inside t → 0 < (d.curve e t).2) :
    ∃ p : PolygonalDrawing G, p.drawing.point = d.point ∧
      ∀ e t, Inside t → 0 < (p.drawing.curve e t).2 := by
  let upper : Set Plane := Prod.snd ⁻¹' Ioi (0 : ℝ)
  have closedUpper : closure upper = Prod.snd ⁻¹' Ici (0 : ℝ) := by
    rw [show upper = Prod.snd ⁻¹' Ioi (0 : ℝ) from rfl,
      ← isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd,closure_Ioi]
  have convexUpper : Convex ℝ upper := (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  exact d.exists_polygonalDrawing_in_edgeRegions_of_sites (fun _ => upper)
    (fun _ => isOpen_Ioi.preimage continuous_snd) (fun _ => convexUpper)
    (fun e => closedUpper.symm ▸ point (G.src e)) (fun e => closedUpper.symm ▸ point (G.dst e)) inside

end PlanarHom.MultiGraph.PlaneDrawing
