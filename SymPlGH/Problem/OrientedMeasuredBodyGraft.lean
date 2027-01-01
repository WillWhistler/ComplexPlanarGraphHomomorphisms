module

public import SymPlGH.Problem.ReadExposedBodyCap
public import SymPlGH.Problem.Original.OriginalBranchSuccessor

/-!
# A measured branch graft has the printed original head successor

The current body contour has one coherent sign. The actual tail
cap reads that sign in the old owner model. The resulting splice
preserves the sign and reads the head's printed cyclic row.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set unitInterval Kasteleyn PlanarityLRRealization PlaneOrientation

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- Grow the actual old body using its original cap direction. The
new measured word has exactly the new numbered head successor. -/
theorem exists_selectedRibbon_attachOrientedMeasured [Finite V] [Finite E] [DecidableEq E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (stripSupport : ∀ e, D.support ∩ (S e).closedStrip = range (edgeCorePath C e))
    (original : RotationRows G)
    (rows : ∀ v, NumberedRimCapMeasure (C v).chart (outgoingRibbonCap S v))
    {sign : ℤ} (T : SelectedSubgraph G) (d : Dart E)
    (printed : original.row (G.dartPair (d.1,!d.2)).1 ~r
      List.ofFn (fun i => ((rows (G.dartPair (d.1,!d.2)).1).label i).val))
    (tailSign : planeSign (C (G.dartPair d).1).chart = sign)
    (headSign : planeSign (C (G.dartPair (d.1,!d.2)).1).chart = sign)
    (tail : (G.dartPair d).1 ∈ T.vertices) (head : (G.dartPair d).2 ∉ T.vertices)
    (H : Plane ≃ₜ Plane) (old : homeomorphicClosedDisk H = selectedRibbon C S T)
    {base : Plane} {front back : List (Dart E)}
    (W : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk H))
      base (front ++ d :: back))
    (signed : W.HasWinding sign) (offBase : base ∉ range ((S d.1).capArc d.2)) :
    ∃ (L : Plane ≃ₜ Plane) (child : List (Dart E))
      (_branch : OriginalRibbonBranch C S d child)
      (N : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk L))
        base (front ++ (child ++ back))),
      homeomorphicClosedDisk L = selectedRibbon C S (T.attachOccurrence d.1) ∧
      N.HasWinding sign ∧
      ((d.1,!d.2) :: child).formPerm = (original.row (G.dartPair d).2).formPerm := by
  obtain ⟨e,side⟩ := d
  obtain ⟨L,child,B,N,shape,u,v,uPos,uv,vShort,first,last,capRead,capInner,intersect,
    prefixRead,branchRead,lastRead⟩ := exists_selectedRibbon_attachMeasuredWithBranchAndRead C S
      verticesApart stripsApart stripSupport T (e,side) tail head H old W offBase
  have unused : e ∉ T.edges := by
    intro live
    apply head
    cases side
    · exact T.source_mem e live
    · exact T.target_mem e live
  have nonloop : G.src e ≠ G.dst e := by
    intro loop
    apply head
    cases side
    · change G.src e ∈ T.vertices
      exact loop.symm ▸ (show G.dst e ∈ T.vertices from tail)
    · change G.dst e ∈ T.vertices
      exact loop ▸ (show G.src e ∈ T.vertices from tail)
  have sameCap := read_selectedRibbon_exposedCapTips C S verticesApart stripsApart T e side tail unused
    H old W (rows _) (by rw [tailSign]; exact signed) uPos uv vShort capRead capInner
  have direction := B.child_successor_at_measuredTail C S original rows e side child
    (headSign.trans tailSign.symm) printed nonloop (stripSupport e)
    (first.trans sameCap.1) (last.trans sameCap.2)
  have thin : interior (W.path '' Icc u v) = ∅ := by
    rw [← capRead]
    exact Subset.antisymm ((interior_mono (range_subset_iff.mpr ((S e).capArc_on_frontier side))).trans
      (interior_frontier (homeomorphicClosedDisk_isCompact (C (G.dartPair (e,side)).1).chart).isClosed).subset)
      (empty_subset _)
  let path := B.arc.path.cast first.symm last.symm
  have inBranch : range path ⊆ homeomorphicClosedDisk B.chart := by
    intro x onArc
    have onBoundary : x ∈ frontier (homeomorphicClosedDisk B.chart) := B.rim.symm.subset (Or.inl onArc)
    exact (homeomorphicClosedDisk_isCompact B.chart).isClosed.closure_subset onBoundary.1
  have inside : homeomorphicClosedDisk H ⊆ homeomorphicClosedDisk L := by
    rw [old,shape]
    rintro x (plate | band)
    · obtain ⟨w,there⟩ := mem_iUnion.mp plate
      have kept : w.val ∈ (T.attachOccurrence e).vertices := by
        rw [T.attachOccurrence_vertices_at_head (e,side) tail]
        exact Or.inl w.property
      exact vertexDisk_subset_selectedRibbon C S (T.attachOccurrence e) kept there
    · obtain ⟨f,there⟩ := mem_iUnion.mp band
      exact Or.inr (mem_iUnion_of_mem ⟨f.val,mem_insert_of_mem _ f.property⟩ there)
  have nextSigned : N.HasWinding sign := signed.graft uv.le path intersect thin inBranch inside
    prefixRead branchRead lastRead
  have reassoc {word word' : List (Dart E)}
      (N' : BasedRimWord (originalDartCutPoint C) D.support (frontier (homeomorphicClosedDisk L)) base word)
      (order : word = word') (h : N'.HasWinding sign) :
      (order ▸ N' : BasedRimWord (originalDartCutPoint C) D.support
        (frontier (homeomorphicClosedDisk L)) base word').HasWinding sign := by
    subst word'
    exact h
  exact ⟨L,child,B,List.append_assoc front child back ▸ N,shape,
    reassoc N (List.append_assoc front child back) nextSigned,direction⟩

end PlanarHom.MultiGraph.PlaneDrawing
