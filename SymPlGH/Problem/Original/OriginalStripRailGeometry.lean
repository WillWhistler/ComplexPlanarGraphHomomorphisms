module

public import SymPlGH.Problem.Ribbon.RibbonStripCellWindows
public import SymPlGH.Problem.Ribbon.RibbonOutlineDrawing
public import SymPlGH.Problem.Placed.PlacedRibbonCapRows

/-!
# The exact rails joining the original strip tips

Each longitudinal side meets a cap precisely at its tagged tip.
The two rails never share a point. Neither rail is an old track.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip

open Set unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {C : ∀ v, ExactDrawingVertexDisk D v (U v)}
variable {e : E} {R : Set Plane}

variable (S : ExactDrawingEdgeStrip C e R)

/-- The lower or upper tip at one literal original strip end. -/
def stripTip (atSource upper : Bool) : Plane :=
  S.capArc atSource (if upper then 1 else 0)

/-- Trace one original rail from the chosen end to its mate. -/
def originalRail (atSource upper : Bool) :
    Path (S.stripTip atSource upper) (S.stripTip (!atSource) upper) where
  toContinuousMap := (S.sideArc upper).comp (orientedTime (!atSource))
  source' := by
    change S.sideArc upper (orientedTime (!atSource) 0) = S.stripTip atSource upper
    unfold stripTip
    rw [← S.sideArc_end atSource upper]
    congr 1
    cases atSource <;> norm_num [orientedTime,reverseTime]
  target' := by
    change S.sideArc upper (orientedTime (!atSource) 1) = S.stripTip (!atSource) upper
    unfold stripTip
    rw [← S.sideArc_end (!atSource) upper]
    congr 1
    cases atSource <;> norm_num [orientedTime,reverseTime]

/-- Each original rail of the strip has the same range as the side arc on the same side. -/
theorem originalRail_range (atSource upper : Bool) :
    range (S.originalRail atSource upper) = range (S.sideArc upper) := by
  change range (S.sideArc upper ∘ orientedTime (!atSource)) = _
  rw [range_comp,(orientedTime_involutive (!atSource)).surjective.range_eq,image_univ]

/-- An original rail is injective. -/
theorem originalRail_simple (atSource upper : Bool) : Function.Injective (S.originalRail atSource upper) :=
  (S.sideArc_injective upper).comp (orientedTime_injective _)

/-- Trace the cap from the selected tip to the opposite tip. -/
def originalCapPath (atSource upper : Bool) :
    Path (S.stripTip atSource upper) (S.stripTip atSource (!upper)) where
  toContinuousMap := (S.capArc atSource).comp (orientedTime upper)
  source' := by
    change S.capArc atSource (orientedTime upper 0) = _
    unfold stripTip
    congr 1
    cases upper <;> norm_num [orientedTime,reverseTime]
  target' := by
    change S.capArc atSource (orientedTime upper 1) = _
    unfold stripTip
    congr 1
    cases upper <;> norm_num [orientedTime,reverseTime]

/-- An original cap path traces the cap arc at its end. -/
theorem originalCapPath_range (atSource upper : Bool) :
    range (S.originalCapPath atSource upper) = range (S.capArc atSource) := by
  change range (S.capArc atSource ∘ orientedTime upper) = _
  rw [range_comp,(orientedTime_involutive upper).surjective.range_eq,image_univ]

/-- An original cap path is injective. -/
theorem originalCapPath_simple (atSource upper : Bool) :
    Function.Injective (S.originalCapPath atSource upper) :=
  (S.capArc_injective atSource).comp (orientedTime_injective _)

/-- The only contact of a longitudinal side with an end cap is
its matching corner, with the original transverse name. -/
theorem range_sideArc_inter_capArc (atSource upper : Bool) :
    range (S.sideArc upper) ∩ range (S.capArc atSource) = {S.stripTip atSource upper} := by
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,hit⟩
    have atEnd := (S.chart_mem_capArc_iff atSource _ _).mp hit
    have clock : t = if atSource then 0 else 1 := by
      apply Subtype.ext
      cases atSource <;> exact atEnd.1
    exact mem_singleton_iff.mpr ((congrArg (S.sideArc upper) clock).trans (S.sideArc_end atSource upper))
  · rintro h
    subst p
    exact ⟨⟨_,S.sideArc_end atSource upper⟩,mem_range_self _⟩

/-- The two side arcs of a strip are disjoint. -/
theorem range_sideArc_apart (upper : Bool) :
    Disjoint (range (S.sideArc upper)) (range (S.sideArc (!upper))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨s,same⟩
  have clash := congrArg Prod.snd (S.chart.injective same)
  cases upper
  · exact (ne_of_gt (neg_lt_self S.width_pos)) clash
  · exact (ne_of_lt (neg_lt_self S.width_pos)) clash

/-- If the drawing meets the closed strip only in the edge core, each side arc avoids the drawing. -/
theorem range_sideArc_off_support (upper : Bool)
    (trace : D.support ∩ S.closedStrip = range (edgeCorePath C e)) :
    Disjoint (range (S.sideArc upper)) D.support := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t,rfl⟩ onGraph
  obtain ⟨z,read⟩ := trace.subset ⟨onGraph,ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := C) (R := fun _ => R) S upper t⟩
  have zero := congrArg Prod.snd (S.chart.injective ((S.axis z).trans read))
  cases upper
  · exact (neg_ne_zero.mpr S.width_pos.ne') zero.symm
  · exact S.width_pos.ne' zero.symm

/-- The original cap is the whole intersection with its owner
when the strip has two different ends. -/
theorem inter_owner_eq_cap (atSource : Bool) (nonloop : G.src e ≠ G.dst e) :
    S.closedStrip ∩ (C (G.dartPair (e,atSource)).1).disk = range (S.capArc atSource) := by
  rw [S.closedStrip_inter_vertexDisk]
  ext p
  constructor
  · intro haveCap
    obtain ⟨⟨s,atEnd⟩,read⟩ := mem_iUnion.mp haveCap
    have same : s = atSource := by
      cases s <;> cases atSource
      · rfl
      · exact (nonloop atEnd.symm).elim
      · exact (nonloop atEnd).elim
      · rfl
    exact same ▸ read
  · exact fun h => mem_iUnion_of_mem ⟨atSource,rfl⟩ h

/-- The full strip frontier consists exactly of its two caps and
its two literal longitudinal rails. -/
theorem frontier_strip_eq_caps_sides :
    frontier S.closedStrip =
      (⋃ b : Bool, range (S.capArc b)) ∪ ⋃ b : Bool, range (S.sideArc b) := by
  refine Subset.antisymm S.frontier_strip_subset_caps_sides ?_
  have closed : IsClosed S.closedStrip := S.closedStrip_eq_disk ▸ (homeomorphicClosedDisk_isCompact S.diskChart).isClosed
  rw [closed.frontier_eq]
  rintro z (cap | rail)
  · obtain ⟨b,t,rfl⟩ := mem_iUnion.mp cap
    refine ⟨ExactDrawingEdgeStrip.capArc_mem_closedStrip (C := C) (R := fun _ => R) S b t,?_⟩
    rw [S.capArc_coordinates,S.chart_mem_interior_strip_iff]
    cases b <;> simp [capPosition]
  · obtain ⟨b,t,rfl⟩ := mem_iUnion.mp rail
    refine ⟨ExactDrawingEdgeStrip.sideArc_mem_closedStrip (C := C) (R := fun _ => R) S b t,?_⟩
    change ¬ S.chart ((t : ℝ),if b then S.width else -S.width) ∈ interior S.closedStrip
    rw [S.chart_mem_interior_strip_iff]
    cases b <;> simp

end PlanarHom.MultiGraph.PlaneDrawing.ExactDrawingEdgeStrip
