module

public import SymPlGH.Problem.Ribbon.RibbonStripCellWindows
public import SymPlGH.Problem.Directed.DirectedCycleJordan
public import SymPlGH.Problem.RedexDiskSeamArc

/-!
# Sew one original vertex disk to its incident strip end

The two disks meet along exactly the named cap. Sewing absorbs
every interior cap point and keeps its two corners on the frontier.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set Kasteleyn unitInterval

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane} (S : ExactDrawingEdgeStrip C e R)

/-- Each cap arc lies in the closed end chart disk at its end. -/
theorem capArc_mem_endChart (atSource : Bool) (t : I) :
    S.capArc atSource t ∈ homeomorphicClosedDisk (S.endChart atSource) := by
  have atCap : S.chart (capPosition atSource,S.width*(2*(t : ℝ)-1)) ∈ range (S.capArc atSource) :=
    (S.capArc_coordinates atSource t) ▸ mem_range_self t
  have bound := ((S.chart_mem_capArc_iff atSource _ _).mp atCap).2
  rw [S.capArc_coordinates,S.endChart_disk]
  refine ⟨_,⟨?_,abs_le.mp bound⟩,rfl⟩
  cases atSource <;> norm_num [capPosition]

/-- The exact contact with this old vertex, including when the whole
strip has another cap on the same vertex, is just this one cap. -/
theorem vertexDisk_inter_endChart (atSource : Bool) :
    (C (G.dartPair (e,atSource)).1).disk ∩ homeomorphicClosedDisk (S.endChart atSource) =
      range (S.capArc atSource) := by
  ext z
  constructor
  · rintro ⟨inVertex,inEnd⟩
    rw [S.endChart_disk] at inEnd
    obtain ⟨⟨x,y⟩,⟨xBounds,yBounds⟩,rfl⟩ := inEnd
    have along : x ∈ Icc (0 : ℝ) 1 := by
      cases atSource
      · exact ⟨(by norm_num : (0 : ℝ) ≤ 1/2).trans xBounds.1,xBounds.2⟩
      · exact ⟨xBounds.1,xBounds.2.trans (by norm_num : (1/2 : ℝ) ≤ 1)⟩
    have yFit : |y| ≤ S.width := abs_le.mpr yBounds
    have contact := (S.contact (G.dartPair (e,atSource)).1 x y along yFit).mp inVertex
    apply (S.chart_mem_capArc_iff atSource x y).mpr
    refine ⟨?_,yFit⟩
    rcases contact with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · cases atSource
      · have impossible : (1/2 : ℝ) ≤ 0 := xBounds.1
        norm_num at impossible
      · rfl
    · cases atSource
      · rfl
      · have impossible : (1 : ℝ) ≤ 1/2 := xBounds.2
        norm_num at impossible
  · rintro ⟨t,rfl⟩
    have closed := (homeomorphicClosedDisk_isCompact (C (G.dartPair (e,atSource)).1).chart).isClosed
    exact ⟨closed.closure_subset (S.capArc_on_frontier atSource t).1,S.capArc_mem_endChart atSource t⟩

/-- The short end and its vertex disk sew to one Jordan disk. Its only
frontier points on the original cap are the two literal corners. -/
theorem exists_sewnEndDisk (atSource : Bool) :
    ∃ H : Plane ≃ₜ Plane,
      homeomorphicClosedDisk H =
        (C (G.dartPair (e,atSource)).1).disk ∪ homeomorphicClosedDisk (S.endChart atSource) ∧
      frontier (homeomorphicClosedDisk H) ∩ range (S.capArc atSource) =
        {S.capArc atSource 0,S.capArc atSource 1} := by
  let vertex := C (G.dartPair (e,atSource)).1
  let P : Path (S.capArc atSource 0) (S.capArc atSource 1) :=
    ⟨S.capArc atSource,rfl,rfl⟩
  have simple : Function.Injective P := S.capArc_injective atSource
  have arc : Schoenflies.IsArcBetween (euclideanCoordinates '' range (S.capArc atSource))
      (euclideanCoordinates (S.capArc atSource 0)) (euclideanCoordinates (S.capArc atSource 1)) :=
    DirectedSimpleCycle.path_isArcBetween P simple
  have apart : S.capArc atSource 0 ≠ S.capArc atSource 1 :=
    (S.capArc_injective atSource).ne zero_ne_one
  have seam : homeomorphicClosedDisk vertex.chart ∩ homeomorphicClosedDisk (S.endChart atSource) =
      range (S.capArc atSource) := S.vertexDisk_inter_endChart atSource
  have onVertex : range (S.capArc atSource) ⊆ frontier (homeomorphicClosedDisk vertex.chart) :=
    range_subset_iff.mpr (S.capArc_on_frontier atSource)
  have thin : interior (range (S.capArc atSource)) = ∅ := by
    apply eq_empty_of_subset_empty
    rw [← interior_frontier (homeomorphicClosedDisk_isCompact vertex.chart).isClosed]
    exact interior_mono onVertex
  have onEnd := (thinDiskIntersection_subset_frontiers vertex.chart (S.endChart atSource) seam thin).trans
    inter_subset_right
  exact exists_gluedDisk_of_boundaryArc_with_exact_seam vertex.chart (S.endChart atSource)
    arc apart seam onVertex onEnd

/-- A cap interior point has a whole open neighbourhood in the union
of the actual full vertex disk and strip. -/
theorem capArc_mem_interior_vertex_strip (atSource : Bool) (t : I) (inside : Inside t) :
    S.capArc atSource t ∈ interior ((C (G.dartPair (e,atSource)).1).disk ∪ S.closedStrip) := by
  obtain ⟨H,shape,frontierRead⟩ := S.exists_sewnEndDisk atSource
  have atCap : S.capArc atSource t ∈ range (S.capArc atSource) := mem_range_self t
  have there : S.capArc atSource t ∈ homeomorphicClosedDisk H :=
    shape.symm ▸ Or.inr (S.capArc_mem_endChart atSource t)
  have offRim : S.capArc atSource t ∉ frontier (homeomorphicClosedDisk H) := by
    intro on
    have endPoint := frontierRead ▸ (show S.capArc atSource t ∈
      frontier (homeomorphicClosedDisk H) ∩ range (S.capArc atSource) from ⟨on,atCap⟩)
    rcases mem_insert_iff.mp endPoint with start | finish
    · exact (show (0 : I) < t from inside.1).ne' ((S.capArc_injective atSource) start)
    · exact (show t < (1 : I) from inside.2).ne ((S.capArc_injective atSource) (mem_singleton_iff.mp finish))
  have inInterior : S.capArc atSource t ∈ interior (homeomorphicClosedDisk H) := by
    by_contra no
    exact offRim ⟨subset_closure there,no⟩
  rw [shape] at inInterior
  exact interior_mono (union_subset_union_right _ (S.endChart_subset_strip atSource)) inInterior

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
