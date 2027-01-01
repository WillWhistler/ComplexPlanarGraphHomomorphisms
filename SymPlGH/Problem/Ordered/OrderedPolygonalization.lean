module

public import SymPlGH.Problem.AdjacentPairGraph
public import PlanarHom.PlanarPolygonalization

/-!
# Polygonal refinement relative to the ordered boundary

Restrict each middle-arc corridor to the open upper half-plane.
The old port and vertex positions stay fixed, and the straight
radial tails retain positive height away from their endpoints.
-/

@[expose] public section

noncomputable section

open Set unitInterval
open scoped Convex

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing

private def upperHalfPlane : Set Plane := {x | 0 < x.2}

private theorem upperHalfPlane_isOpen : IsOpen upperHalfPlane :=
  isOpen_lt continuous_const continuous_snd

private def upperCorridors {V E : Type} {G : MultiGraph V E} {d : PlaneDrawing G}
    {r : ℝ} (T : d.Trimming r) (C : T.Corridors) (middle : ∀ e, T.middle e ⊆ upperHalfPlane) :
    T.Corridors := by
  let _ : LocallyConnectedSpace Plane :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
      intro x U hU
      obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
      exact ⟨Metric.ball x ε,hsub,Metric.isOpen_ball,Metric.mem_ball_self hε,
        (convex_ball x ε).isConnected ⟨x,Metric.mem_ball_self hε⟩⟩)
  let upperRegion (e : E) := C.region e ∩ upperHalfPlane
  let regions (e : E) := connectedComponentIn (upperRegion e) (T.port (e,false))
  have middleIn (e : E) : T.middle e ⊆ upperRegion e := fun _ hx =>
    ⟨C.contains_middle e hx,middle e hx⟩
  have sub (e : E) : regions e ⊆ upperRegion e := connectedComponentIn_subset _ _
  exact {
    region := regions
    isOpen := fun e => ((C.isOpen e).inter upperHalfPlane_isOpen).connectedComponentIn
    isConnected := fun e => isConnected_connectedComponentIn_iff.mpr (middleIn e (T.port_mem_middle (e,false)))
    contains_middle := fun e => (T.isConnected_middle e).isPreconnected.subset_connectedComponentIn
      (T.port_mem_middle (e,false)) (middleIn e)
    pairwise_disjoint := fun e f neq => (C.pairwise_disjoint e f neq).mono
      ((sub e).trans Set.inter_subset_left) ((sub f).trans Set.inter_subset_left)
    avoids_forbidden := fun e => (sub e).trans (Set.inter_subset_left.trans (C.avoids_forbidden e)) }

private theorem upperCorridors_upper {V E : Type} {G : MultiGraph V E} {d : PlaneDrawing G}
    {r : ℝ} (T : d.Trimming r) (C : T.Corridors)
    (middle : ∀ e, T.middle e ⊆ upperHalfPlane) (e : E) :
    (upperCorridors T C middle).region e ⊆ upperHalfPlane :=
  (connectedComponentIn_subset _ _).trans Set.inter_subset_right

private theorem segment_pos_height_of_ne_start {a b p : Plane}
    (bottom : 0 ≤ a.2) (top : 0 < b.2) (segment : p ∈ [a -[ℝ] b]) (notStart : p ≠ a) :
    0 < p.2 := by
  rw [segment_eq_image_lineMap] at segment
  obtain ⟨t,ht,rfl⟩ := segment
  have positive : 0 < t := by
    refine lt_of_le_of_ne ht.1 (Ne.symm ?_)
    intro zero
    apply notStart
    simp [zero]
  have read : (AffineMap.lineMap a b t).2 = (1-t)*a.2+t*b.2 := by
    simp [AffineMap.lineMap_apply_module]
  rw [read]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) bottom) (mul_pos positive top)

private theorem polygonal_curve_mem_envelope {V E : Type} {G : MultiGraph V E} {d : PlaneDrawing G}
    {r : ℝ} {T : d.Trimming r} (C : T.Corridors) (positive : 0 < r)
    (separation : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v))
    (e : E) (t : I) :
    (C.polygonalDrawing positive separation).drawing.curve e t ∈ C.edgeEnvelope e := by
  let witness := C.exists_polygonal_edge positive separation e
  let path := Classical.choose witness
  have subset := (Classical.choose_spec witness).2
  change path.strictPath t ∈ C.edgeEnvelope e
  apply subset
  rw [← Polygonal.Chain.range_strictPath]
  exact ⟨t,rfl⟩

/-- A finite ordered drawing may be made polygonal without moving
its vertices or allowing any edge interiors onto the boundary. -/
theorem OrderedBoundaryDrawing.exists_orderedPolygonalDrawing {V E : Type} [Finite V] [Finite E]
    {n : ℕ} {G : MultiGraph (Fin n ⊕ V) E} (D : OrderedBoundaryDrawing G) :
    ∃ p : PolygonalDrawing G, p.drawing.point = D.drawing.point ∧
      ∀ e t, Inside t → 0 < (p.drawing.curve e t).2 := by
  obtain ⟨r,positive,separation⟩ := D.drawing.exists_vertex_radius
  let T := D.drawing.trimming positive separation
  obtain ⟨C⟩ := T.exists_corridors positive separation
  have middle (e : E) : T.middle e ⊆ upperHalfPlane := by
    rintro _ ⟨t,ht,rfl⟩
    exact D.privateCurves e t (T.middle_inside e ht)
  let U := upperCorridors T C middle
  let p := U.polygonalDrawing positive separation
  have points : p.drawing.point = D.drawing.point := rfl
  have pointUpper (v : Fin n ⊕ V) : 0 ≤ (D.drawing.point v).2 := by
    rcases v with i | v
    · rw [D.boundaryAxis]
    · exact (D.privateVertices v).le
  have portUpper (e : E) (b : Bool) : 0 < (T.port (e,b)).2 := by
    cases b
    · exact D.privateCurves e (T.left e) (T.left_inside e)
    · exact D.privateCurves e (T.right e) (T.right_inside e)
  refine ⟨p,points,?_⟩
  intro e t ht
  have support := polygonal_curve_mem_envelope U positive separation e t
  change p.drawing.curve e t ∈ (T.radial (e,false) ∪ U.region e) ∪ T.radial (e,true) at support
  rcases support with (left | inner) | right
  · exact segment_pos_height_of_ne_start (pointUpper (T.portVertex (e,false))) (portUpper e false)
      left (by
        intro heq
        exact p.drawing.interior_avoids e t ht (T.portVertex (e,false)) (heq.trans (congr_fun points _).symm))
  · exact upperCorridors_upper T C middle e inner
  · exact segment_pos_height_of_ne_start (pointUpper (T.portVertex (e,true))) (portUpper e true)
      right (by
        intro heq
        exact p.drawing.interior_avoids e t ht (T.portVertex (e,true)) (heq.trans (congr_fun points _).symm))

end SymPlGH
