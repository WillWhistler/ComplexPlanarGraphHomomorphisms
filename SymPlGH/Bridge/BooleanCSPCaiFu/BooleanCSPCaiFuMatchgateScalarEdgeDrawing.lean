module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateScalarEdge
public import PlanarHom.Tensor
public import PlanarHom.PlanarNeighborhoods

/-!
# Draw the scalar edge beyond an ordered open graph

The old drawing stays in place. Compactness of its finite support
provides an x-coordinate beyond every old point and curve; the new
edge is a horizontal segment there at height one.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom PlanarHom.MultiGraph unitInterval
open scoped Classical

noncomputable section

def scalarOneEdgeGraph : MultiGraph (Fin 2) (Fin 1) where
  src _ := 0
  dst _ := 1

def scalarOldDrawingBound {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing) : ℝ :=
  Classical.choose
    (D.isCompact_support.isBounded.subset_ball_lt 1 (0 : Plane))

private theorem scalarOldDrawingBound_gt_one
    {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing) :
    1 < scalarOldDrawingBound D :=
  (Classical.choose_spec
    (D.isCompact_support.isBounded.subset_ball_lt 1 (0 : Plane))).1

private theorem oldDrawing_support_x_lt_bound
    {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing)
    (point : Plane) (hpoint : point ∈ D.support) :
    point.1 < scalarOldDrawingBound D := by
  have hball := (Classical.choose_spec
    (D.isCompact_support.isBounded.subset_ball_lt 1 (0 : Plane))).2
    hpoint
  have hdist : dist point 0 < scalarOldDrawingBound D :=
    Metric.mem_ball.mp hball
  have hcoord : dist point.1 (0 : ℝ) ≤ dist point (0 : Plane) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have habs : |point.1| < scalarOldDrawingBound D := by
    simpa only [Real.dist_eq, sub_zero] using hcoord.trans_lt hdist
  exact (abs_lt.mp habs).2

theorem oldDrawing_point_x_lt_bound
    {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing) (vertex : V) :
    (D.point vertex).1 < scalarOldDrawingBound D :=
  oldDrawing_support_x_lt_bound D _ (Or.inl ⟨vertex, rfl⟩)

theorem oldDrawing_curve_x_lt_bound
    {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing) (edge : E) (t : I) :
    (D.curve edge t).1 < scalarOldDrawingBound D :=
  oldDrawing_support_x_lt_bound D _
    (Or.inr (Set.mem_iUnion.mpr ⟨edge, ⟨t, rfl⟩⟩))

def scalarSegmentPoint (R : ℝ) (vertex : Fin 2) : Plane :=
  (R + 1 + vertex.val, 1)

def scalarSegmentCurve (R : ℝ) : C(I, Plane) :=
  ⟨fun t => (R + 1 + (t : ℝ), 1), by fun_prop⟩

theorem scalarSegmentPoint_x_gt (R : ℝ) (vertex : Fin 2) :
    R < (scalarSegmentPoint R vertex).1 := by
  have hnon : (0 : ℝ) ≤ vertex.val := Nat.cast_nonneg _
  dsimp [scalarSegmentPoint]
  linarith

theorem scalarSegmentCurve_x_gt (R : ℝ) (t : I) :
    R < (scalarSegmentCurve R t).1 := by
  have ht := t.property.1
  dsimp [scalarSegmentCurve]
  linarith

def appendScalarSegmentDrawing
    {V E : Type*} [Finite V] [Finite E]
    {G : MultiGraph V E} (D : G.PlaneDrawing) :
    (G.disjointUnion scalarOneEdgeGraph).PlaneDrawing := by
  let R := scalarOldDrawingBound D
  refine {
    point := Sum.elim D.point (scalarSegmentPoint R)
    point_injective := ?_
    curve := Sum.elim D.curve (fun _ => scalarSegmentCurve R)
    curve_zero := ?_
    curve_one := ?_
    interior_injective := ?_
    interior_avoids := ?_ }
  · rintro (old | new) (old' | new') h
    · exact congrArg Sum.inl (D.point_injective h)
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_point_x_lt_bound D old
      have hgt := scalarSegmentPoint_x_gt R new'
      change (D.point old).1 = (scalarSegmentPoint R new').1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_point_x_lt_bound D old'
      have hgt := scalarSegmentPoint_x_gt R new
      change (scalarSegmentPoint R new).1 = (D.point old').1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have hx := congrArg Prod.fst h
      have hv : new.val = new'.val := by
        dsimp [scalarSegmentPoint] at hx
        exact_mod_cast (show (new.val : ℝ) = new'.val by linarith)
      exact congrArg Sum.inr (Fin.ext hv)
  · rintro (old | new)
    · exact D.curve_zero old
    · change scalarSegmentCurve R 0 = scalarSegmentPoint R 0
      simp [scalarSegmentCurve, scalarSegmentPoint]
  · rintro (old | new)
    · exact D.curve_one old
    · change scalarSegmentCurve R 1 = scalarSegmentPoint R 1
      simp [scalarSegmentCurve, scalarSegmentPoint]
  · rintro (old | new) (old' | new') s t hs ht h
    · obtain ⟨heq, hst⟩ := D.interior_injective old old' s t hs ht h
      exact ⟨congrArg Sum.inl heq, hst⟩
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_curve_x_lt_bound D old s
      have hgt := scalarSegmentCurve_x_gt R t
      change (D.curve old s).1 = (scalarSegmentCurve R t).1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_curve_x_lt_bound D old' t
      have hgt := scalarSegmentCurve_x_gt R s
      change (scalarSegmentCurve R s).1 = (D.curve old' t).1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have heq : new = new' := Subsingleton.elim _ _
      have hst : s = t := by
        apply Subtype.ext
        have hx := congrArg Prod.fst h
        dsimp [scalarSegmentCurve] at hx
        linarith
      exact ⟨congrArg Sum.inr heq, hst⟩
  · rintro (old | new) t ht (oldVertex | newVertex) h
    · exact D.interior_avoids old t ht oldVertex h
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_curve_x_lt_bound D old t
      have hgt := scalarSegmentPoint_x_gt R newVertex
      change (D.curve old t).1 =
        (scalarSegmentPoint R newVertex).1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have hx := congrArg Prod.fst h
      have hlt := oldDrawing_point_x_lt_bound D oldVertex
      have hgt := scalarSegmentCurve_x_gt R t
      change (scalarSegmentCurve R t).1 = (D.point oldVertex).1 at hx
      exact False.elim (by dsimp [R] at hgt; linarith)
    · have hx := congrArg Prod.fst h
      fin_cases newVertex <;>
        dsimp [scalarSegmentCurve, scalarSegmentPoint] at hx <;>
          norm_num at hx <;> dsimp [Inside] at ht <;>
            norm_num [hx] at ht

namespace OrderedOpenWeightedGraph

variable {K : Type} {n m e : ℕ}
  (graph : OrderedOpenWeightedGraph K n m e)

def scalarEdgeIncidenceEquiv (scalar : K) :
    IncidenceEquiv
      (graph.toMultiGraph.disjointUnion scalarOneEdgeGraph)
      ((graph.addScalarEdge scalar).toMultiGraph) where
  vertex := scalarEdgeVertexEquiv n m
  edge := finSumFinEquiv
  src_eq := by
    intro row
    cases row with
    | inl old =>
        change (graph.addScalarEdge scalar).source (Fin.castAdd 1 old) =
          scalarEdgeVertexEquiv n m (.inl (graph.source old))
        exact graph.addScalarEdge_source_old scalar old
    | inr new =>
        have hnew : new = 0 := Subsingleton.elim _ _
        subst new
        change (graph.addScalarEdge scalar).source (scalarEdgeLast e) =
          scalarEdgeVertexEquiv n m (.inr 0)
        exact graph.addScalarEdge_source_new scalar
  dst_eq := by
    intro row
    cases row with
    | inl old =>
        change (graph.addScalarEdge scalar).target (Fin.castAdd 1 old) =
          scalarEdgeVertexEquiv n m (.inl (graph.target old))
        exact graph.addScalarEdge_target_old scalar old
    | inr new =>
        have hnew : new = 0 := Subsingleton.elim _ _
        subst new
        change (graph.addScalarEdge scalar).target (scalarEdgeLast e) =
          scalarEdgeVertexEquiv n m (.inr 1)
        exact graph.addScalarEdge_target_new scalar

theorem scalarEdgeVertexEquiv_port (port : Fin n) :
    scalarEdgeVertexEquiv n m
      (.inl (.inl port)) = .inl port := by
  simp [scalarEdgeVertexEquiv]

/-- Extend an ordered upper-half-plane drawing by one disjoint
horizontal segment above the axis. The existing external coordinates
and their strict order are unchanged. -/
def OrderedHalfPlaneDrawing.addScalarEdge
    (D : graph.OrderedHalfPlaneDrawing) (scalar : K) :
    (graph.addScalarEdge scalar).OrderedHalfPlaneDrawing where
  drawing := (appendScalarSegmentDrawing D.drawing).transport
    (graph.scalarEdgeIncidenceEquiv scalar)
  portOnAxis := by
    intro port
    change ((appendScalarSegmentDrawing D.drawing).point
      ((scalarEdgeVertexEquiv n m).symm (.inl port))).2 = 0
    rw [← scalarEdgeVertexEquiv_port (n := n) (m := m) port,
      Equiv.symm_apply_apply]
    exact D.portOnAxis port
  portOrder := by
    intro first second hlt
    change ((appendScalarSegmentDrawing D.drawing).point
      ((scalarEdgeVertexEquiv n m).symm (.inl first))).1 <
      ((appendScalarSegmentDrawing D.drawing).point
      ((scalarEdgeVertexEquiv n m).symm (.inl second))).1
    rw [← scalarEdgeVertexEquiv_port (n := n) (m := m) first,
      ← scalarEdgeVertexEquiv_port (n := n) (m := m) second,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact D.portOrder hlt
  vertexUpper := by
    intro vertex
    obtain ⟨old | added, rfl⟩ :=
      (scalarEdgeVertexEquiv n m).surjective vertex
    · change 0 ≤ ((appendScalarSegmentDrawing D.drawing).point
        ((scalarEdgeVertexEquiv n m).symm
          (scalarEdgeVertexEquiv n m (.inl old)))).2
      simpa [appendScalarSegmentDrawing] using D.vertexUpper old
    · change 0 ≤ ((appendScalarSegmentDrawing D.drawing).point
        ((scalarEdgeVertexEquiv n m).symm
          (scalarEdgeVertexEquiv n m (.inr added)))).2
      simp [appendScalarSegmentDrawing, scalarSegmentPoint]
  curveUpper := by
    intro edge t
    obtain ⟨old | added, rfl⟩ := finSumFinEquiv.surjective edge
    · change 0 ≤ ((appendScalarSegmentDrawing D.drawing).curve
        (finSumFinEquiv.symm (finSumFinEquiv (.inl old))) t).2
      simpa [appendScalarSegmentDrawing] using D.curveUpper old t
    · change 0 ≤ ((appendScalarSegmentDrawing D.drawing).curve
        (finSumFinEquiv.symm (finSumFinEquiv (.inr added))) t).2
      simp [appendScalarSegmentDrawing, scalarSegmentCurve]

theorem addScalarEdge_hasOrderedHalfPlaneDrawing
    (D : Nonempty graph.OrderedHalfPlaneDrawing) (scalar : K) :
    Nonempty (graph.addScalarEdge scalar).OrderedHalfPlaneDrawing := by
  obtain ⟨drawing⟩ := D
  exact ⟨OrderedHalfPlaneDrawing.addScalarEdge graph drawing scalar⟩

/-- A projectively scaled ordered half-plane graph signature has a
literal graph realization over the same field. The scalar is the
weight of one isolated edge and is not required to be invertible. -/
theorem absorbScaledOrderedHalfPlaneGraph [Field K]
    (table : (Fin n → Fin 2) → K)
    (scalar : K) (drawing : Nonempty graph.OrderedHalfPlaneDrawing)
    (hscale : ∀ word : Fin n → Fin 2,
      table word = scalar * graph.signature word) :
    ∃ (inner edges : ℕ)
      (exactGraph : OrderedOpenWeightedGraph K n inner edges),
      Nonempty exactGraph.OrderedHalfPlaneDrawing ∧
      ∀ word, table word = exactGraph.signature word := by
  refine ⟨m + 2, e + 1, graph.addScalarEdge scalar,
    graph.addScalarEdge_hasOrderedHalfPlaneDrawing drawing scalar, ?_⟩
  intro word
  rw [hscale, graph.addScalarEdge_signature]

end OrderedOpenWeightedGraph

end
end SymPlGH.Bridge
