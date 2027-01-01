module

public import SymPlGH.Problem.JordanModelCoordinates
public import Schoenflies.OverlayGraph

/-!
# Exact native edge occurrences for a straight-segment drawing

The vertex and edge addresses are the literal vertices and pieces
of the supplied graph. Changing planar coordinates preserves every
point of its drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

abbrev SegmentGraphOccurrences.model := euclideanCoordinates.toHomeomorph
open SegmentGraphOccurrences

variable {T : Graph Schoenflies.Plane Schoenflies.Piece}
variable (D : T.IsDrawing Schoenflies.segmentDrawing)

include D in
theorem segment_link (e : T.edgeSet) :
    T.IsLink e.val e.val.1 e.val.2 := by
  have link := (D.edge_param e.property).2.2
  simpa [Schoenflies.segmentDrawing] using link

/-- Keep one native occurrence for each actual oriented piece. -/
def segmentOccurrenceGraph : MultiGraph T.vertexSet T.edgeSet where
  src e := ⟨e.val.1,(segment_link D e).left_mem⟩
  dst e := ⟨e.val.2,(segment_link D e).right_mem⟩

def segmentOccurrenceArc (e : T.edgeSet) : C(I,Plane) where
  toFun t := model.symm (Schoenflies.segmentDrawing e.val t)
  continuous_toFun := by
    exact model.symm.continuous.comp (AffineMap.lineMap_continuous.comp continuous_subtypeVal)

theorem arc_on (e : T.edgeSet) (t : I) :
    Schoenflies.segmentDrawing e.val t ∈ Graph.edgeArc Schoenflies.segmentDrawing e.val :=
  ⟨t,t.property,rfl⟩

include D in
theorem no_interior_vertex (e : T.edgeSet) {t : I} (inside : Inside t)
    (v : T.vertexSet) :
    Schoenflies.segmentDrawing e.val t ≠ v.val := by
  intro there
  have on := D.vertex_mem_edgeArc (segment_link D e) v.property (there ▸ arc_on e t)
  have inj := (D.edge_param e.property).2.1
  rcases on with source | target
  · have first : Schoenflies.segmentDrawing e.val 0 = e.val.1 := by simp [Schoenflies.segmentDrawing]
    exact inside.1.ne' (inj t.property (show (0 : ℝ) ∈ I by simp) (there.trans (source.trans first.symm)))
  · have last : Schoenflies.segmentDrawing e.val 1 = e.val.2 := by simp [Schoenflies.segmentDrawing]
    exact inside.2.ne (inj t.property (show (1 : ℝ) ∈ I by simp) (there.trans (target.trans last.symm)))

/-- The native drawing uses exactly the old segment parameters. -/
def segmentOccurrenceDrawing : PlaneDrawing (segmentOccurrenceGraph D) where
  point v := model.symm v.val
  point_injective := fun _ _ same => Subtype.ext (model.symm.injective same)
  curve := segmentOccurrenceArc
  curve_zero := by
    intro e
    change model.symm (Schoenflies.segmentDrawing e.val 0) = model.symm e.val.1
    simp [Schoenflies.segmentDrawing]
  curve_one := by
    intro e
    change model.symm (Schoenflies.segmentDrawing e.val 1) = model.symm e.val.2
    simp [Schoenflies.segmentDrawing]
  interior_injective := by
    intro e f s t insideS insideT same
    have equal : Schoenflies.segmentDrawing e.val s = Schoenflies.segmentDrawing f.val t :=
      model.symm.injective same
    have edge : e = f := by
      by_contra different
      have nd : e.val ≠ f.val := fun h => different (Subtype.ext h)
      have onVertex := D.arcs_meet_at_vertex e.property f.property nd (arc_on e s) (equal.symm ▸ arc_on f t)
      exact no_interior_vertex D e insideS ⟨_,onVertex⟩ rfl
    subst f
    exact ⟨rfl,Subtype.ext ((D.edge_param e.property).2.1 s.property t.property equal)⟩
  interior_avoids := fun e t ht v equal => no_interior_vertex D e ht v (model.symm.injective equal)

/-- Read the same literal vertices and edge support in the native plane. -/
theorem segmentOccurrenceDrawing_support :
    (segmentOccurrenceDrawing D).support = model.symm '' T.pointSet Schoenflies.segmentDrawing := by
  ext x
  constructor
  · rintro (⟨v,rfl⟩ | along)
    · exact ⟨v.val,Graph.vertexSet_subset_pointSet v.property,rfl⟩
    · obtain ⟨e,t,rfl⟩ := Set.mem_iUnion.mp along
      exact ⟨_,Graph.edgeArc_subset_pointSet e.property (arc_on e t),rfl⟩
  · rintro ⟨p,on,rfl⟩
    rcases on with onVertex | onEdge
    · exact Or.inl ⟨⟨p,onVertex⟩,rfl⟩
    · obtain ⟨e,he,t,ht,rfl⟩ := Set.mem_iUnion₂.mp onEdge
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨e,he⟩,⟨⟨t,ht⟩,rfl⟩⟩)

end PlanarHom.MultiGraph
