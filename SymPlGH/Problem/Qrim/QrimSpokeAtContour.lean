module

public import SymPlGH.Problem.Qrim.QrimOriginalSpoke
public import SymPlGH.Problem.Selected.SelectedRibbonWinding

/-!
# Attach a column spoke to its actual return-tree rim

The spokes use the measured exposed caps of the same selected
forest. A lane touches the selected ribbon exactly at its own
tail tip. It misses every other row ribbon.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {A : ExactRibbonAtlas D} {d : Dart E}

/-- Any selected ribbon that avoids this spoke and its opposite
old site meets the lane only at its original tail cap, if it keeps
that cap's owner. -/
theorem QrimSpokeLanes.path_inter_selectedRibbon (L : QrimSpokeLanes A d)
    (T : G.SelectedSubgraph) (unused : d.1 ∉ T.edges) (headOff : (G.dartPair d).2 ∉ T.vertices)
    (b : Bool) :
    range (L.path b) ∩ selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip T =
      if (G.dartPair d).1 ∈ T.vertices then {(A.strip d.1).stripTip d.2 b} else ∅ := by
  let S := A.strip d.1
  have head : (G.dartPair (d.1,!d.2)).1 = (G.dartPair d).2 := by
    rcases d with ⟨e,dir⟩
    cases dir <;> rfl
  have first (p : Plane) (rail : p ∈ range (S.sideArc b)) : p ∈ S.closedStrip := by
    obtain ⟨t,rfl⟩ := rail
    exact ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := fun v => (A.vertex v).rayAligned)
      (R := fun _ => univ) S b t
  have armOff (t : I) (e : T.edges) : L.headArm b t ∉ (A.strip e.val).closedStrip := by
    intro on
    by_cases atTip : t = 1
    · have inSpoke : L.headArm b t ∈ S.closedStrip := by
        rw [atTip,(L.headArm b).target]
        exact ExactDrawingEdgeStrip.capArc_mem_closedStrip
          (C := fun v => (A.vertex v).rayAligned) (R := fun _ => univ) S (!d.2) (if b then 1 else 0)
      exact disjoint_left.mp (A.strips (fun same : d.1 = e.val => unused (same ▸ e.property))) inSpoke on
    · have inside : L.headArm b t ∈ interior (A.vertex (G.dartPair d).2).rayAligned.disk := by
        simpa only [ExactDrawingVertexDisk.rayAligned_disk] using L.armInside b t atTip
      exact disjoint_left.mp ((A.strip e.val).closedStrip_avoids_disk_interior _) on inside
  have only : ∀ p ∈ range (L.path b) ∩ selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip T,
      (G.dartPair d).1 ∈ T.vertices ∧ p = S.stripTip d.2 b := by
    intro p meets
    rcases meets with ⟨route,owner⟩
    rw [L.path_range] at route
    rcases route with rail | ⟨t,rfl⟩
    · rcases owner with plate | band
      · obtain ⟨v,here⟩ := mem_iUnion.mp plate
        have atCap : p ∈ S.closedStrip ∩ (A.vertex v.val).rayAligned.disk := ⟨first p rail,here⟩
        rw [S.closedStrip_inter_vertexDisk] at atCap
        obtain ⟨side,visit⟩ := mem_iUnion.mp atCap
        have direction : side.val = d.2 := by
          by_contra other
          exact headOff (head ▸ ((Bool.eq_not_of_ne other) ▸ side.property) ▸ v.property)
        have atTail : (G.dartPair d).1 = v.val := by
          have atOwner := side.property
          rw [direction] at atOwner
          exact atOwner
        have hit : p ∈ range (S.sideArc b) ∩ range (S.capArc d.2) := ⟨rail,direction ▸ visit⟩
        exact ⟨atTail ▸ v.property,mem_singleton_iff.mp ((S.range_sideArc_inter_capArc d.2 b).subset hit)⟩
      · obtain ⟨e,here⟩ := mem_iUnion.mp band
        exact (disjoint_left.mp (A.strips (fun same : d.1 = e.val => unused (same ▸ e.property)))
          (first p rail) here).elim
    · rcases owner with plate | band
      · obtain ⟨v,here⟩ := mem_iUnion.mp plate
        have other : (G.dartPair d).2 ≠ v.val := fun eq => headOff (eq ▸ v.property)
        have inHead := L.armFits b (mem_range_self t)
        rw [ExactDrawingVertexDisk.rayAligned_disk] at here
        exact (disjoint_left.mp (A.disks other) inHead here).elim
      · obtain ⟨e,here⟩ := mem_iUnion.mp band
        exact (armOff t e here).elim
  by_cases source : (G.dartPair d).1 ∈ T.vertices
  · rw [ite_eq_left source]
    apply Subset.antisymm (fun p h => mem_singleton_iff.mpr (only p h).2)
    intro p h
    rw [mem_singleton_iff.mp h]
    have onFrontier := S.capArc_on_frontier d.2 (if b then 1 else 0)
    refine ⟨(L.path b).source_mem_range,vertexDisk_subset_selectedRibbon _ _ T source ?_⟩
    exact (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset onFrontier.1
  · rw [ite_eq_right source]
    exact eq_empty_iff_forall_notMem.mpr (fun p h => source (only p h).1)

end SymPlGH.TwoSorted
