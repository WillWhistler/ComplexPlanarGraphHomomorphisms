module

public import SymPlGH.Problem.Selected.SelectedForestRibbonDisk
public import SymPlGH.Problem.StripCapLocalSide
public import SymPlGH.Problem.Placed.PlacedRibbonCapRows

/-!
# The original owner side of an exposed body cap

The selected ribbon and the original owner agree on an open
neighbourhood of each unused cap point. All other old plates and
all selected strips are closed and disjoint from that cap.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Set Metric unitInterval Kasteleyn

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}
variable {U : V → Set Plane} {R : E → Set Plane}
variable (C : ∀ v, ExactDrawingVertexDisk D v (U v))
variable (S : ∀ e, ExactDrawingEdgeStrip C e (R e))

/-- A local open read of the selected ribbon at an unused cap. -/
theorem exists_selectedRibbon_capWindow [Finite V] [Finite E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (F : SelectedSubgraph G) (e : E) (side : Bool)
    (tail : (G.dartPair (e,side)).1 ∈ F.vertices) (unused : e ∉ F.edges)
    (t : I) :
    ∃ W : Set Plane, IsOpen W ∧ (S e).capArc side t ∈ W ∧
      selectedRibbon C S F ∩ W = (C (G.dartPair (e,side)).1).disk ∩ W ∧
      interior (selectedRibbon C S F) ∩ W = interior (C (G.dartPair (e,side)).1).disk ∩ W := by
  let v := (G.dartPair (e,side)).1
  let oldPlates := ⋃ w : {w : V // w ∈ F.vertices ∧ w ≠ v}, (C w.val).disk
  let oldBands := ⋃ f : F.edges, (S f.val).closedStrip
  let W := (oldPlates ∪ oldBands)ᶜ
  have platesClosed : IsClosed oldPlates :=
    isClosed_iUnion_of_finite (fun w => (homeomorphicClosedDisk_isCompact (C w.val).chart).isClosed)
  have bandsClosed : IsClosed oldBands :=
    isClosed_iUnion_of_finite (fun f => (S f.val).closedStrip_eq_disk ▸
      (homeomorphicClosedDisk_isCompact (S f.val).diskChart).isClosed)
  have WOpen : IsOpen W := (platesClosed.union bandsClosed).isOpen_compl
  have owner : (S e).capArc side t ∈ (C v).disk :=
    (homeomorphicClosedDisk_isCompact (C v).chart).isClosed.closure_subset ((S e).capArc_on_frontier side t).1
  have atCap : (S e).capArc side t ∈ W := by
    rintro (inPlates | inBands)
    · obtain ⟨w,there⟩ := mem_iUnion.mp inPlates
      exact Set.disjoint_left.mp (verticesApart w.property.2) there owner
    · obtain ⟨f,there⟩ := mem_iUnion.mp inBands
      exact Set.disjoint_left.mp (stripsApart (fun equal : e = f.val => unused (equal ▸ f.property)))
        ((S e).capArc_mem_closedStrip side t) there
  have readWindow : selectedRibbon C S F ∩ W = (C v).disk ∩ W := by
    apply Subset.antisymm ?_ (inter_subset_inter_left _ (vertexDisk_subset_selectedRibbon C S F tail))
    rintro p ⟨inPlates | inBands,inW⟩
    · obtain ⟨w,atW⟩ := mem_iUnion.mp inPlates
      by_cases same : w.val = v
      · exact ⟨(congrArg (fun z => (C z).disk) same).subset atW,inW⟩
      · exact (inW (Or.inl (mem_iUnion_of_mem ⟨w.val,w.property,same⟩ atW))).elim
    · exact (inW (Or.inr inBands)).elim
  refine ⟨W,WOpen,atCap,readWindow,?_⟩
  rw [← WOpen.interior_eq,← interior_inter,← interior_inter,readWindow]

/-- The strip's literal local cap model reads the body interior on
the same transverse side as the original tail plate. -/
theorem exists_selectedRibbon_capModelSides [Finite V] [Finite E]
    (verticesApart : Pairwise fun v w => Disjoint (C v).disk (C w).disk)
    (stripsApart : Pairwise fun e f => Disjoint (S e).closedStrip (S f).closedStrip)
    (F : SelectedSubgraph G) (e : E) (side : Bool)
    (tail : (G.dartPair (e,side)).1 ∈ F.vertices) (unused : e ∉ F.edges)
    (H : Plane ≃ₜ Plane) (body : homeomorphicClosedDisk H = selectedRibbon C S F) :
    ∃ δ > (0 : ℝ), δ ≤ (S e).width ∧
      ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ →
        (((S e).capModelChart side (x,y) ∈ homeomorphicClosedDisk H) ↔
          if side then x ≤ 0 else 0 ≤ x) ∧
        (((S e).capModelChart side (x,y) ∈ interior (homeomorphicClosedDisk H)) ↔
          if side then x < 0 else 0 < x) := by
  let M := (S e).capModelChart side
  obtain ⟨W,openW,middle,read,openRead⟩ := exists_selectedRibbon_capWindow C S verticesApart stripsApart F e side tail unused half
  have centre : M 0 ∈ W := by
    change (S e).capModelChart side 0 ∈ W
    rw [(S e).capModelChart_zero]
    exact middle
  have preOpen : IsOpen (M ⁻¹' W) := M.continuous.isOpen_preimage _ openW
  obtain ⟨r,positive,neighbour⟩ := Metric.isOpen_iff.mp preOpen (0 : Plane) centre
  obtain ⟨a,aPos,aWidth,_,sideRead⟩ := (S e).exists_capModelSides side
  let δ := min (a/2) (r/2)
  have δPos : 0 < δ := lt_min (half_pos aPos) (half_pos positive)
  have δModel : δ < a := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨δ,δPos,δModel.le.trans aWidth,fun x y hx hy => ?_⟩
  have near : (x,y) ∈ Metric.ball (0 : Plane) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff]
    have δsmall : δ < r := (min_le_right _ _).trans_lt (by linarith)
    exact ⟨hx.trans_lt δsmall,hy.trans_lt δsmall⟩
  have inW : M (x,y) ∈ W := neighbour near
  have fit := sideRead x y (hx.trans_lt δModel) (hy.trans_lt δModel)
  rw [body]
  exact ⟨(show M (x,y) ∈ selectedRibbon C S F ↔ M (x,y) ∈ (C (G.dartPair (e,side)).1).disk from
      ⟨fun h => (read.subset ⟨h,inW⟩).1,fun h => (read.superset ⟨h,inW⟩).1⟩).trans fit.1,
    (show M (x,y) ∈ interior (selectedRibbon C S F) ↔ M (x,y) ∈ interior (C (G.dartPair (e,side)).1).disk from
      ⟨fun h => (openRead.subset ⟨h,inW⟩).1,fun h => (openRead.superset ⟨h,inW⟩).1⟩).trans fit.2⟩

end PlanarHom.MultiGraph.PlaneDrawing
