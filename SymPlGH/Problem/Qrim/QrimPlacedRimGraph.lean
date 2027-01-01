module

public import SymPlGH.Problem.Qrim.QrimMeasuredLanes
public import SymPlGH.Problem.Placed.PlacedBoundaryPaths

/-!
# Draw the complete paid Q-rim on the original clipped body

The new vertices are exactly the two cap tips of every issued
visit. The paid return copies already supply the crossing pins.
The new edges are the two flanks of every visit and the gap
to its actual next visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.QrimPlacedRows

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing
open Set unitInterval Kasteleyn
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G} {A : ExactRibbonAtlas D}
  {returns : Finset E} {column : V → Bool} (C : QrimPlacedRows A returns column)

/-- The vertices of the clipped body: its vertices and cuts, together with the return coupon sites. -/
abbrev BodySite :=
  (V ⊕ (qrimReturnCuts A C.activeReturns).Cut) ⊕
    (QrimReturnDart C.activeReturns × (Fin 2 ⊕ (Fin 4 ⊕ Empty)))

/-- The cap tips of the rim: a visit and a side. -/
abbrev Tip := C.Visit × Bool

/-- The edges of the rim: the gaps between visits and the lanes at tips. -/
abbrev RimEdge := C.Visit ⊕ C.Tip

/-- The flank names the original column or the actual transverse
port of this same paid crossing. -/
def laneDestination (i : C.Tip) : C.BodySite :=
  if col : column (G.dartPair (C.dart i.1)).2 = true
  then .inl (.inl (G.dartPair (C.dart i.1)).2)
  else .inr (⟨C.dart i.1,C.dart_is_active i.1 (Bool.eq_false_of_not_eq_true col)⟩,.inl (if i.2 then 1 else 0))

/-- No extra edge joins the two Q pins inside a return coupon.
Their column relation is already provided by the paid crossing. -/
def rimLaneGraph : MultiGraph (C.BodySite ⊕ C.Tip) C.RimEdge where
  src
    | .inl u => .inr (u,(C.dart u).2)
    | .inr i => .inr i
  dst
    | .inl u => .inr (C.next u,!(C.dart (C.next u)).2)
    | .inr i => .inl (C.laneDestination i)

/-- The actual labelled-graph shape before reading binary table indices. -/
def fullPaidRimGraph (h : ℕ) :=
  (qrimPaidReturnBody A C.activeReturns h).glueAtBoundary C.rimLaneGraph

private theorem laneDestination_read {h : ℕ} (old : PlaneDrawing (qrimPaidReturnBody A C.activeReturns h))
    (oldPoint : ∀ v : V, old.point (.inl (.inl v)) = D.point v)
    (pinPoint : ∀ (d : QrimReturnDart C.activeReturns) (upper : Bool),
      old.point (.inr (d,.inl (if upper then 1 else 0))) =
        qrimReturnPort A d.val (qrimReturnColumnPort upper))
    (i : C.Tip) :
    old.point (C.laneDestination i) = C.flankTarget i := by
  by_cases col : column (G.dartPair (C.dart i.1)).2 = true
  · rw [laneDestination,dite_eq_left col,flankTarget,ite_eq_left col]
    exact oldPoint _
  · rw [laneDestination,dite_eq_right col,flankTarget,ite_eq_right col]
    exact pinPoint _ _

set_option backward.isDefEq.respectTransparency false in
/-- All counted gaps and flanks are attached simultaneously to
the old graph and its actual paid coupons. This draws the printed
graph on the same points, keeping both sides of every old loop. -/
theorem exists_fullPaidRimDrawing (h : ℕ) :
    ∃ drawing : PlaneDrawing (C.fullPaidRimGraph h),
      (∀ v : V, drawing.point (.inl (.inl (.inl v))) = D.point v) ∧
      (∀ (d : QrimReturnDart C.activeReturns) (upper : Bool),
        drawing.point (.inl (.inr (d,.inl (if upper then 1 else 0)))) =
          qrimReturnPort A d.val (qrimReturnColumnPort upper)) ∧
      (∀ i : C.Tip, drawing.point (.inr i) = C.tip i) ∧
      (∀ u : C.Visit, drawing.curve (.inr (.inl u)) = (C.gap u).toContinuousMap) ∧
      (∀ i : C.Tip, drawing.curve (.inr (.inr i)) = (C.flank i).toContinuousMap) := by
  obtain ⟨old,pointRead,pinRead,supportRead⟩ := exists_qrimPaidReturnBodyDrawing A C.activeReturns h
  have oldPoint (v : V) : old.point (.inl (.inl v)) = D.point v := pointRead (.inl v)
  have exactTarget := C.laneDestination_read old oldPoint pinRead
  let paths (e : C.RimEdge) : Path ((Sum.elim old.point C.tip) (C.rimLaneGraph.src e))
      ((Sum.elim old.point C.tip) (C.rimLaneGraph.dst e)) :=
    match e with
    | .inl u => C.gap u
    | .inr i => (C.flank i).cast rfl (exactTarget i)
  have tipOff (i : C.Tip) : C.tip i ∉ old.support := by
    intro hit
    rcases supportRead hit with oldPoint | coupon
    · exact qrimCapTip_off_oldSupport A _ _ (qrimClippedReturnDrawing_support A C.activeReturns oldPoint)
    · obtain ⟨d,inWindow⟩ := mem_iUnion.mp coupon
      exact qrimCapTip_off_returnWindow A _ d.val _ inWindow
  have simple (e : C.RimEdge) : Function.Injective (paths e) := by
    rcases e with u | i
    · exact C.gap_simple u
    · exact C.flank_simple i
  have offOld (e : C.RimEdge) (t : I) (inside : Inside t) : paths e t ∉ old.support := by
    rintro hit
    rcases e with u | i
    · change C.gap u t ∈ old.support at hit
      rcases supportRead hit with oldCurve | coupon
      · exact disjoint_left.mp (C.gap_off_oldSupport u) (mem_range_self t)
          (qrimClippedReturnDrawing_support A C.activeReturns oldCurve)
      · obtain ⟨d,inWindow⟩ := mem_iUnion.mp coupon
        exact disjoint_left.mp (C.gap_off_returnWindow u d) (mem_range_self t) inWindow
    · change C.flank i t ∈ old.support at hit
      have outer : C.flank i t = C.flankTarget i := by
        rcases supportRead hit with oldCurve | coupon
        · exact C.flank_off_oldSupport_except_target i _ (mem_range_self t)
            (qrimClippedReturnDrawing_support A C.activeReturns oldCurve)
        · obtain ⟨d,inWindow⟩ := mem_iUnion.mp coupon
          exact C.flank_off_returnWindow_except_target i d _ (mem_range_self t) inWindow
      exact inside.2.ne (congrArg Subtype.val (C.flank_simple i (outer.trans (C.flank i).target.symm)))
  have gapEnds (u : C.Visit) (x : Plane) (read : x = C.gap u 0 ∨ x = C.gap u 1) :
      x ∈ ({(Sum.elim old.point C.tip) (C.rimLaneGraph.src (.inl u)),
        (Sum.elim old.point C.tip) (C.rimLaneGraph.dst (.inl u))} : Set Plane) := by
    rcases read with left | right
    · exact Or.inl (left.trans (C.gap u).source)
    · exact Or.inr (mem_singleton_iff.mpr (right.trans (C.gap u).target))
  have meet : ∀ e f, e ≠ f → range (paths e) ∩ range (paths f) ⊆
      {(Sum.elim old.point C.tip) (C.rimLaneGraph.src e),
        (Sum.elim old.point C.tip) (C.rimLaneGraph.dst e)} := by
    rintro (u | i) (v | j) apart p ⟨first,second⟩
    · exact (disjoint_left.mp (C.gaps_disjoint u v (fun same => apart (congrArg Sum.inl same))) first second).elim
    · have correct := (C.flank_at_closedRow j u.1 p second (C.gap_on_closedRow u first)).2
      exact gapEnds u p (correct.symm ▸ C.gap_at_capTip u j (correct ▸ first))
    · exact Or.inl (C.flank_at_closedRow i v.1 p first (C.gap_on_closedRow v second)).2
    · exact Or.inr (mem_singleton_iff.mpr ((C.flanks_meet i j (fun same => apart (congrArg Sum.inr same))
        p first second).trans (exactTarget i).symm))
  have avoid : ∀ (e : C.RimEdge) (i : C.Tip), C.tip i ∈ range (paths e) →
      C.tip i ∈ ({(Sum.elim old.point C.tip) (C.rimLaneGraph.src e),
        (Sum.elim old.point C.tip) (C.rimLaneGraph.dst e)} : Set Plane) := by
    rintro (u | j) i hit
    · exact gapEnds u _ (C.gap_at_capTip u i hit)
    · exact Or.inl (C.flank_at_closedRow j i.1.1 (C.tip i) hit (C.tip_on_closedRow i)).2
  let drawing := old.glueAtBoundaryPaths C.tip C.tip_injective tipOff paths simple offOld meet avoid
  exact ⟨drawing,oldPoint,pinRead,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end SymPlGH.TwoSorted.QrimPlacedRows
