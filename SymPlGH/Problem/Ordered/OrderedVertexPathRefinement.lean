module

public import SymPlGH.Problem.IndexedVertexPathPatch
public import SymPlGH.Problem.Ordered.OrderedGraphDrawing

/-!
# Ordered drawings after private vertex path refinement

Every original incidence is retained at a named trimmed port. A
private vertex is replaced by an inward path. Each original
terminal keeps its centre and uses a radial star.
-/

@[expose] public section

noncomputable section

open Set unitInterval

namespace SymPlGH.OrderedVertexPathRefinement

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing PlanarHom.Fisher

variable {n : ℕ} {V E : Type} {G : MultiGraph (Fin n ⊕ V) E} {D : PlaneDrawing G}
    {radius : ℝ} (T : D.Trimming radius) (order : G.IncidenceOrdering)

/-- The sites of a patch: the single centre of the radial star at a port, and one per incidence at
    a private vertex. -/
def Site : Fin n ⊕ V → Type
  | .inl _ => Unit
  | .inr v => Fin (order.degree (.inr v))

/-- The edges of a patch: the radial star at a port, and a path through the incidences at a private
    vertex. -/
def PatchEdge : (v : Fin n ⊕ V) → Type
  | .inl i => T.PortAt (.inl i)
  | .inr v => Fin (order.degree (.inr v)) ⊕ Fin (order.degree (.inr v)-1)

/-- The patch at a vertex: a radial star at a port, and the indexed vertex path at a private
    vertex. -/
def patchGraph (v : Fin n ⊕ V) : MultiGraph (T.PortAt v ⊕ Site order v) (PatchEdge T order v) := by
  cases v with
  | inl i => exact T.radialStarGraph (.inl i)
  | inr v => exact IndexedVertexPathPatch.graph T order (.inr v)

/-- The vertices of the refined graph: the two ends of each edge and the patch sites. -/
abbrev Vertex := (E × Bool) ⊕ Σ v, Site order v
/-- The edges of the refined graph: the original edges and the patch edges. -/
abbrev Edge := E ⊕ Σ v, PatchEdge T order v

/-- The graph obtained by refining each private vertex into a path along its rotation. -/
def graph : MultiGraph (Vertex order) (Edge T order) :=
  T.assembledGraph (Site order) (PatchEdge T order) (patchGraph T order)

/-- The boundary vertices of the refined graph are the original
terminal centres, in their original order. -/
def boundary : Fin n ↪ Vertex order where
  toFun i := .inr ⟨.inl i,()⟩
  inj' := fun _ _ equal =>
    Sum.inl_injective (congrArg Sigma.fst (Sum.inr.inj equal))

variable (positive : 0 < radius)
    (separation : ∀ v p, p ∈ D.forbidden v → 4*radius < dist p (D.point v))
    (projection : ℝ)
    (monotone : ∀ v, StrictMono
      (fun i => linearProjection projection (IndexedVertexPathPatch.portPoint T order v i)))

/-- The plane drawing of each patch. -/
def patchDrawing (v : Fin n ⊕ V) : PlaneDrawing (patchGraph T order v) := by
  cases v with
  | inl i => exact T.radialStarDrawing (.inl i) positive
  | inr v => exact IndexedVertexPathPatch.drawing T order (.inr v) positive projection (monotone _)

theorem OrderedOrderedVertexPathRefinement.patch_port (v : Fin n ⊕ V) (p : T.PortAt v) :
    (patchDrawing T order positive projection monotone v).point (.inl p) = T.port p.val := by
  cases v with
  | inl _ => rfl
  | inr v => exact IndexedVertexPathPatch.drawing_port T order (.inr v) positive projection (monotone _) p
open OrderedOrderedVertexPathRefinement

theorem patch_point_dist (v : Fin n ⊕ V) (w : Site order v) :
    dist ((patchDrawing T order positive projection monotone v).point (.inr w))
      (D.point v) < radius := by
  cases v with
  | inl i => exact T.radialStar_private_inside (.inl i) positive w
  | inr v => exact IndexedVertexPathPatch.drawing_private_dist T order (.inr v) positive projection (monotone _) w

theorem patch_curve_dist (v : Fin n ⊕ V) (e : PatchEdge T order v) (t : I) (inside : Inside t) :
    dist ((patchDrawing T order positive projection monotone v).curve e t) (D.point v) < radius := by
  cases v with
  | inl i => exact T.radialStar_curve_inside (.inl i) positive e t inside
  | inr v => exact IndexedVertexPathPatch.drawing_curve_dist T order (.inr v) positive projection (monotone _) e t inside

/-- The plane drawing of the refined graph, assembled from the patch drawings. -/
def drawing : PlaneDrawing (graph T order) :=
  T.assembledDrawing (Site order) (PatchEdge T order) (patchGraph T order)
    positive separation (patchDrawing T order positive projection monotone)
    (patch_port T order positive projection monotone)
    (patch_point_dist T order positive projection monotone)
    (patch_curve_dist T order positive projection monotone)

/-- Refinement keeps the boundary vertex positions. -/
@[simp] theorem drawing_boundary (i : Fin n) :
    (drawing T order positive separation projection monotone).point (boundary order i) =
      D.point (.inl i) := rfl

private theorem trimPort_upper (curveUpper : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (p : E × Bool) : 0 < (T.port p).2 := by
  rcases p with ⟨e,b⟩
  cases b
  · exact curveUpper e (T.left e) (T.left_inside e)
  · exact curveUpper e (T.right e) (T.right_inside e)

theorem host_point_upper (pointUpper : ∀ v, 0 ≤ (D.point v).2)
    (curveUpper : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (v : Vertex order) :
    0 ≤ ((drawing T order positive separation projection monotone).point v).2 := by
  rcases v with (p | ⟨i | v,w⟩)
  · exact (trimPort_upper T curveUpper p).le
  · exact pointUpper (.inl i)
  · exact (InwardPathPatch.drawing_private_height
      (D.point (.inr v)) (IndexedVertexPathPatch.portPoint T order (.inr v))
      positive (IndexedVertexPathPatch.port_sphere T order (.inr v)) projection (monotone _)
      (pointUpper (.inr v)) (fun i => trimPort_upper T curveUpper _) w).le

theorem host_curve_upper (pointUpper : ∀ v, 0 ≤ (D.point v).2)
    (curveUpper : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (e : Edge T order) (t : I) (inside : Inside t) :
    0 < ((drawing T order positive separation projection monotone).curve e t).2 := by
  rcases e with (e | ⟨i | v,e⟩)
  · exact curveUpper e (T.trimParameter e t) (T.middle_inside e (T.trimParameter_mem e t))
  · exact straightCurve_height_pos (D.point (.inl i)) (T.port e.val)
      (pointUpper (.inl i)) (trimPort_upper T curveUpper e.val) t inside.1
  · exact InwardPathPatch.drawing_curve_height
      (D.point (.inr v)) (IndexedVertexPathPatch.portPoint T order (.inr v))
      positive (IndexedVertexPathPatch.port_sphere T order (.inr v)) projection (monotone _)
      (pointUpper (.inr v)) (fun i => trimPort_upper T curveUpper _) e t inside

/-- Refining private vertices keeps the same ordered exterior
terminals. The half-edges and original occurrences remain literal. -/
def orderedDrawing (pointUpper : ∀ v, 0 ≤ (D.point v).2)
    (curveUpper : ∀ e t, Inside t → 0 < (D.curve e t).2)
    (axis : ∀ i : Fin n, (D.point (.inl i)).2 = 0)
    (ordered : StrictMono (fun i : Fin n => (D.point (.inl i)).1)) :
    OrderedBoundaryDrawing (reindexOrderedPorts (graph T order) (boundary order)) :=
  OrderedBoundaryDrawing.ofPorts (drawing T order positive separation projection monotone)
    (boundary order) (host_point_upper T order positive separation projection monotone pointUpper curveUpper)
    (host_curve_upper T order positive separation projection monotone pointUpper curveUpper)
    (fun i => by rw [drawing_boundary,axis]) (by simpa only [drawing_boundary] using ordered)

/-- Every actual ordered graph admits the stated path refinement
on all its private vertices. -/
theorem exists_orderedRefinement [Fintype V] [Fintype E] (original : OrderedBoundaryDrawing G) :
    ∃ r : ℝ, ∃ T : original.drawing.Trimming r, ∃ order : G.IncidenceOrdering,
      Nonempty (OrderedBoundaryDrawing (reindexOrderedPorts (graph T order) (boundary order))) := by
  obtain ⟨r,positive,separation⟩ := original.drawing.exists_vertex_radius
  let T := original.drawing.trimming positive separation
  obtain ⟨projection,order,monotone⟩ := exists_projected_incidenceOrdering T
  have points (v : Fin n ⊕ V) : 0 ≤ (original.drawing.point v).2 := by
    rcases v with i | v
    · rw [original.boundaryAxis]
    · exact (original.privateVertices v).le
  refine ⟨r,T,order,⟨orderedDrawing T order positive separation projection ?_
    points original.privateCurves original.boundaryAxis original.boundaryOrder⟩⟩
  intro v
  simpa only [IndexedVertexPathPatch.portPoint_eq] using monotone v

end SymPlGH.OrderedVertexPathRefinement
