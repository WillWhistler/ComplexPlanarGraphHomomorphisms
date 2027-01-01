module

public import SymPlGH.Problem.SegmentGraphOccurrences
public import Schoenflies.Graph.CycleJordan

/-!
# The exact simple arc between two drawn segment-tree vertices

The path follows the original drawn tree and retains both
original vertex points as its named ends.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph

open Set unitInterval

/-- Realize the simple path between two vertices of the drawn
segment tree without changing either named endpoint. -/
theorem exists_segmentTreeVertexArc {T : Graph Schoenflies.Plane Schoenflies.Piece}
    (tree : T.IsTree) (drawing : T.IsDrawing Schoenflies.segmentDrawing)
    (left right : T.vertexSet) (different : left ≠ right) :
    ∃ path : Path ((segmentOccurrenceDrawing drawing).point left)
        ((segmentOccurrenceDrawing drawing).point right),
      Function.Injective path ∧ Set.range path ⊆ (segmentOccurrenceDrawing drawing).support := by
  obtain ⟨walk,onWalk⟩ := tree.connected.exists_isPath left.property right.property
  have nonempty : walk ≠ [] := by
    intro empty
    have same : left.val = right.val := by
      apply Graph.IsWalk.eq_of_nil
      simpa only [empty] using onWalk.isWalk
    exact different (Subtype.ext same)
  obtain ⟨f,continuous,simple,range,firstPoint,lastPoint⟩ := drawing.path_isArcBetween onWalk nonempty
  let path : Path ((segmentOccurrenceDrawing drawing).point left)
      ((segmentOccurrenceDrawing drawing).point right) :=
    { toContinuousMap :=
        ⟨fun t : I => euclideanCoordinates.symm (f t),
          euclideanCoordinates.symm.continuous.comp (continuousOn_iff_continuous_domRestrict.mp continuous)⟩
      source' := congrArg euclideanCoordinates.symm firstPoint
      target' := congrArg euclideanCoordinates.symm lastPoint }
  refine ⟨path,?_,?_⟩
  · intro s t equal
    exact Subtype.ext (simple s.property t.property (euclideanCoordinates.symm.injective equal))
  · rintro _ ⟨t,rfl⟩
    rw [segmentOccurrenceDrawing_support]
    refine ⟨f t,?_,rfl⟩
    apply Graph.edgesCover_subset_pointSet (fun e member => onWalk.edge_mem member)
    rw [← range]
    exact ⟨t,t.property,rfl⟩

end PlanarHom.MultiGraph
