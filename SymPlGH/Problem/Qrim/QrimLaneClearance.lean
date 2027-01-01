module

public import SymPlGH.Problem.Qrim.QrimSpokeAtContour
public import SymPlGH.Problem.Qrim.QrimReturnFlanks

/-!
# The simultaneous rim lanes at the old strip tips

The return and spoke flanks use the same original cap-tip names.
A return window misses every row disk whose tree does not use
its bearing strip.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
  {A : ExactRibbonAtlas D} {d : Dart E}

/-- The tip of a rim cap: the tip of the strip of its dart on the given side. -/
def qrimCapTip (A : ExactRibbonAtlas D) (k : Dart E × Bool) : Plane :=
  (A.strip k.1.1).stripTip k.1.2 k.2

/-- The cap tip map is injective. -/
theorem qrimCapTip_injective (A : ExactRibbonAtlas D) : Function.Injective (qrimCapTip A) := by
  intro x y same
  by_contra apart
  have startX := (qrimReturnFlank A x.1 x.2).source_mem_range
  have startY := (qrimReturnFlank A y.1 y.2).source_mem_range
  change qrimCapTip A x ∈ _ at startX
  change qrimCapTip A y ∈ _ at startY
  exact disjoint_left.mp (qrimReturnFlanks_disjoint A apart) startX (same.symm ▸ startY)

/-- Every cap tip lies in the disk of its dart's tail. -/
theorem qrimCapTip_in_tailDisk (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    qrimCapTip A (d,b) ∈ (A.vertex (G.dartPair d).1).disk := by
  rw [← ExactDrawingVertexDisk.rayAligned_disk]
  exact (homeomorphicClosedDisk_isCompact _).isClosed.closure_subset
    (((A.strip d.1).capArc_on_frontier d.2 (if b then 1 else 0)).1)

/-- No cap tip lies on the original drawing. -/
theorem qrimCapTip_off_oldSupport (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool) :
    qrimCapTip A (d,b) ∉ D.support :=
  disjoint_left.mp (qrimReturnFlank_off_oldSupport A d b) (qrimReturnFlank A d b).source_mem_range

/-- No cap tip lies in a return window. -/
theorem qrimCapTip_off_returnWindow (A : ExactRibbonAtlas D) (d e : Dart E) (b : Bool) :
    qrimCapTip A (d,b) ∉ qrimReturnWindow A e := fun hit =>
  disjoint_left.mp (qrimReturnWindow_off_disks A e (G.dartPair d).1) hit (qrimCapTip_in_tailDisk A d b)

/-- A window on a return left out of the tree stays away from
that tree's whole closed collar. -/
theorem qrimReturnWindow_off_selectedRibbon (A : ExactRibbonAtlas D) (d : Dart E)
    (T : G.SelectedSubgraph) (unused : d.1 ∉ T.edges) :
    Disjoint (qrimReturnWindow A d) (selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip T) := by
  refine disjoint_left.mpr ?_
  rintro p window (plate | strip)
  · obtain ⟨v,onPlate⟩ := mem_iUnion.mp plate
    exact disjoint_left.mp (qrimReturnWindow_off_disks A d v.val) window
      (by simpa only [ExactDrawingVertexDisk.rayAligned_disk] using onPlate)
  · obtain ⟨e,onStrip⟩ := mem_iUnion.mp strip
    exact disjoint_left.mp (A.strips (fun same : d.1 = e.val => unused (same ▸ e.property)))
      (qrimReturnWindow_subset_band A d window) onStrip

/-- A return lane meets a tree collar only at its actual tail tip, and
only if the collar contains the corresponding old row site. -/
theorem qrimReturnFlank_inter_selectedRibbon (A : ExactRibbonAtlas D) (d : Dart E) (b : Bool)
    (T : G.SelectedSubgraph) (unused : d.1 ∉ T.edges) :
    range (qrimReturnFlank A d b) ∩ selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip T =
      if (G.dartPair d).1 ∈ T.vertices then {qrimCapTip A (d,b)} else ∅ := by
  have only {p : Plane} (onLane : p ∈ range (qrimReturnFlank A d b))
      (onTree : p ∈ selectedRibbon (fun v => (A.vertex v).rayAligned) A.strip T) :
      (G.dartPair d).1 ∈ T.vertices ∧ p = qrimCapTip A (d,b) := by
    rcases onTree with plate | strip
    · obtain ⟨v,onPlate⟩ := mem_iUnion.mp plate
      rw [ExactDrawingVertexDisk.rayAligned_disk] at onPlate
      obtain ⟨t,rfl⟩ := onLane
      have first : t = 0 := by
        by_contra begun
        exact qrimReturnFlank_off_disks A d b t begun v.val onPlate
      rw [first,(qrimReturnFlank A d b).source] at onPlate ⊢
      have same : (G.dartPair d).1 = v.val := by
        by_contra apart
        exact disjoint_left.mp (A.disks apart) (qrimCapTip_in_tailDisk A d b) onPlate
      exact ⟨same.symm ▸ v.property,rfl⟩
    · obtain ⟨e,onStrip⟩ := mem_iUnion.mp strip
      exact (disjoint_left.mp (A.strips (fun same : d.1 = e.val => unused (same ▸ e.property)))
        (qrimReturnFlank_subset_strip A d b onLane) onStrip).elim
  by_cases owns : (G.dartPair d).1 ∈ T.vertices
  · rw [ite_eq_left owns]
    refine Subset.antisymm (fun _ point => mem_singleton_iff.mpr (only point.1 point.2).2) ?_
    rintro p hp
    rw [mem_singleton_iff.mp hp]
    refine ⟨(qrimReturnFlank A d b).source_mem_range,vertexDisk_subset_selectedRibbon _ _ T owns ?_⟩
    rw [ExactDrawingVertexDisk.rayAligned_disk]
    exact qrimCapTip_in_tailDisk A d b
  · rw [ite_eq_right owns]
    exact eq_empty_iff_forall_notMem.mpr fun _ point => owns (only point.1 point.2).1

namespace QrimSpokeLanes

variable (L : QrimSpokeLanes A d)

private theorem rail_inside (b : Bool) : range ((A.strip d.1).sideArc b) ⊆ (A.strip d.1).closedStrip := by
  rintro _ ⟨t,rfl⟩
  exact ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := fun v => (A.vertex v).rayAligned)
    (R := fun _ => univ) (A.strip d.1) b t

/-- A spoke path avoids the return window of every dart on a different edge. -/
theorem path_off_returnWindow (e : Dart E) (b : Bool) (apart : d.1 ≠ e.1) :
    Disjoint (range (L.path b)) (qrimReturnWindow A e) := by
  rw [L.path_range]
  refine disjoint_left.mpr ?_
  rintro p (rail | arm) window
  · exact disjoint_left.mp (A.strips apart) (rail_inside (d := d) b rail)
      (qrimReturnWindow_subset_band A e window)
  · exact disjoint_left.mp (qrimReturnWindow_off_disks A e (G.dartPair d).2) window (L.armFits b arm)

/-- The original column arm also misses a return lane: its
only possible plate contact is in a different actual row disk. -/
theorem path_off_returnFlank (e : Dart E) (b c : Bool) (apart : d.1 ≠ e.1)
    (opposite : (G.dartPair d).2 ≠ (G.dartPair e).1) :
    Disjoint (range (L.path b)) (range (qrimReturnFlank A e c)) := by
  rw [L.path_range]
  refine disjoint_left.mpr ?_
  rintro p (rail | arm) lane
  · exact disjoint_left.mp (A.strips apart) (rail_inside (d := d) b rail)
      (qrimReturnFlank_subset_strip A e c lane)
  · obtain ⟨t,rfl⟩ := lane
    by_cases first : t = 0
    · rw [first,(qrimReturnFlank A e c).source] at arm
      exact disjoint_left.mp (A.disks opposite) (L.armFits b arm) (qrimCapTip_in_tailDisk A e c)
    · exact qrimReturnFlank_off_disks A e c t first _ (L.armFits b arm)

end QrimSpokeLanes

end SymPlGH.TwoSorted
