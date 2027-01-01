module

public import SymPlGH.Problem.Qrim.QrimReturnSubdivision
public import SymPlGH.Problem.Ordered.OrderedEdgeCutsSupport

/-!
# Clip exactly the old intervals occupied by the paid crossings

Keep the three outer pieces of a crossed return and the
unchanged original piece of any other occurrence. A coupon
window then meets the old drawing only at its two row ports.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.PlaneDrawing Kasteleyn
open Set unitInterval RibbonDrawing
open scoped Classical

variable {V E : Type} {G : MultiGraph V E} {D : PlaneDrawing G}

/-- The two old axis intervals to be replaced are pieces 1 and 3,
one at each directed end of the same original return. -/
def qrimOmittedReturnPiece (A : ExactRibbonAtlas D) (active : Finset E)
    (d : Dart E) (live : d.1 ∈ active) : (qrimReturnCuts A active).Piece :=
  ⟨d.1,⟨if d.2 then 1 else 3,by rw [qrimReturnCuts_count,ite_eq_left live]; split <;> decide⟩⟩

private def leftCut (atSource : Bool) : Fin 4 := if atSource then 0 else 2
private def rightCut (atSource : Bool) : Fin 4 := if atSource then 1 else 3

private def inCore (A : ExactRibbonAtlas D) (e : E) :=
  let plate := fun v => (A.vertex v).rayAligned
  middleParameter (edgeCoreSourceTime plate e) (edgeCoreTargetTime plate e) (edgeCoreTime_lt plate e).le

private theorem inCore_strict (A : ExactRibbonAtlas D) (e : E) : StrictMono (inCore A e) :=
  middleParameter_strictMono _ _ (edgeCoreTime_lt (fun v => (A.vertex v).rayAligned) e)

private theorem stripClock_bounds (A : ExactRibbonAtlas D) (d : Dart E) (x : ℝ)
    (window : |x-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1) : x ∈ Icc 0 1 := by
  have maxRadius : qrimReturnRadius A d.1 ≤ 1/8 := min_le_left _ _
  have range := abs_le.mp (window.trans maxRadius)
  rcases d with ⟨e,atSource⟩
  cases atSource <;> simp [qrimReturnClock] at range <;>
    exact ⟨by linarith [range.1],by linarith [range.2]⟩

private def clockBetween (A : ExactRibbonAtlas D) (d : Dart E) (x : ℝ)
    (fits : |x-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1) : I :=
  ⟨x,stripClock_bounds A d x fits⟩

private theorem edgePoint_inCore (A : ExactRibbonAtlas D) (e : E) (t : I) :
    D.curve e (inCore A e t) = (A.strip e).chart ((t : ℝ),0) :=
  ((A.strip e).axis t).symm

private theorem left_fits (A : ExactRibbonAtlas D) (d : Dart E) :
    |qrimReturnClock d.2 - qrimReturnRadius A d.1-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1 := by
  rw [show qrimReturnClock d.2 - qrimReturnRadius A d.1-qrimReturnClock d.2 = -qrimReturnRadius A d.1 by ring,
    abs_neg,abs_of_pos (qrimReturnRadius_pos A d.1)]

private theorem right_fits (A : ExactRibbonAtlas D) (d : Dart E) :
    |qrimReturnClock d.2 + qrimReturnRadius A d.1-qrimReturnClock d.2| ≤ qrimReturnRadius A d.1 := by
  rw [add_sub_cancel_left,abs_of_pos (qrimReturnRadius_pos A d.1)]

private def windowLeft (A : ExactRibbonAtlas D) (d : Dart E) : I :=
  clockBetween A d _ (left_fits A d)
private def windowRight (A : ExactRibbonAtlas D) (d : Dart E) : I :=
  clockBetween A d _ (right_fits A d)

private theorem named_times (A : ExactRibbonAtlas D) (active : Finset E)
    (d : Dart E) (live : d.1 ∈ active) :
    let C := qrimReturnCuts A active
    let omitted := qrimOmittedReturnPiece A active d live
    C.time d.1 omitted.2.castSucc = inCore A d.1 (windowLeft A d) ∧
      C.time d.1 omitted.2.succ = inCore A d.1 (windowRight A d) := by
  let C := qrimReturnCuts A active
  let omitRow := qrimOmittedReturnPiece A active d live
  let l := qrimReturnCutAddress A active live (leftCut d.2)
  let r := qrimReturnCutAddress A active live (rightCut d.2)
  have leftIndex : omitRow.2.castSucc = C.cutIndex l := by
    apply Fin.ext
    change (if d.2 then 1 else 3) = (leftCut d.2).val+1
    cases d.2 <;> rfl
  have rightIndex : omitRow.2.succ = C.cutIndex r := by
    apply Fin.ext
    change (if d.2 then 1 else 3)+1 = (rightCut d.2).val+1
    cases d.2 <;> rfl
  have leftPoint : D.curve d.1 (C.time d.1 (C.cutIndex l)) = qrimReturnPort A d 3 := by
    change D.curve l.1 (C.time l.1 (C.cutIndex l)) = _
    rw [← C.drawing_point_cut D l]
    have atIndex := qrimReturnCuts_point A active live (leftCut d.2)
    rcases d with ⟨e,b⟩
    cases b <;> simpa [l,leftCut] using atIndex
  have rightPoint : D.curve d.1 (C.time d.1 (C.cutIndex r)) = qrimReturnPort A d 1 := by
    change D.curve r.1 (C.time r.1 (C.cutIndex r)) = _
    rw [← C.drawing_point_cut D r]
    have atIndex := qrimReturnCuts_point A active live (rightCut d.2)
    rcases d with ⟨e,b⟩
    cases b <;> simpa [r,rightCut] using atIndex
  have leftRead : D.curve d.1 (inCore A d.1 (windowLeft A d)) = qrimReturnPort A d 3 := by
    rw [edgePoint_inCore,qrimReturnPort_rowLeft]
    rfl
  have rightRead : D.curve d.1 (inCore A d.1 (windowRight A d)) = qrimReturnPort A d 1 := by
    rw [edgePoint_inCore,qrimReturnPort_rowRight]
    rfl
  have coreProper (t : I) : Inside (inCore A d.1 t) :=
    inside_edgeCoreTime (fun v => (A.vertex v).rayAligned)
      (middleParameter_bounds _ _ (edgeCoreTime_lt (fun v => (A.vertex v).rayAligned) d.1).le t)
  change C.time d.1 omitRow.2.castSucc = _ ∧ C.time d.1 omitRow.2.succ = _
  rw [leftIndex,rightIndex]
  exact ⟨(D.interior_injective _ _ _ _ (C.cutTime_inside l) (coreProper _) (leftPoint.trans leftRead.symm)).2,
    (D.interior_injective _ _ _ _ (C.cutTime_inside r) (coreProper _) (rightPoint.trans rightRead.symm)).2⟩

/-- The original support inside the numbered window is precisely
the one numbered subdivision piece occupied by that crossing. -/
theorem qrimReturnWindow_omitted_range (A : ExactRibbonAtlas D) (active : Finset E)
    (d : Dart E) (live : d.1 ∈ active) :
    D.support ∩ qrimReturnWindow A d =
      range (((qrimReturnCuts A active).drawing D).curve (qrimOmittedReturnPiece A active d live)) := by
  let C := qrimReturnCuts A active
  let omitRow := qrimOmittedReturnPiece A active d live
  have times : range (C.parameter omitRow) =
      Icc (inCore A d.1 (windowLeft A d)) (inCore A d.1 (windowRight A d)) := by
    rw [C.parameter_range]
    change Icc (C.time d.1 omitRow.2.castSucc) (C.time d.1 omitRow.2.succ) = _
    exact congrArg₂ Icc (named_times A active d live).1 (named_times A active d live).2
  have params : Icc (inCore A d.1 (windowLeft A d)) (inCore A d.1 (windowRight A d)) =
      (inCore A d.1) '' Icc (windowLeft A d) (windowRight A d) := by
    ext t
    constructor
    · intro atTime
      have outer := middleParameter_bounds (edgeCoreSourceTime (fun v => (A.vertex v).rayAligned) d.1)
        (edgeCoreTargetTime (fun v => (A.vertex v).rayAligned) d.1) (edgeCoreTime_lt _ d.1).le
      obtain ⟨k,read⟩ := middleParameter_surjective_Icc _ _
        (edgeCoreTime_lt (fun v => (A.vertex v).rayAligned) d.1)
        ((outer (windowLeft A d)).1.trans atTime.1) (atTime.2.trans (outer (windowRight A d)).2)
      have read' : inCore A d.1 k = t := read
      refine ⟨k,⟨(inCore_strict A d.1).le_iff_le.mp (read'.symm ▸ atTime.1),
        (inCore_strict A d.1).le_iff_le.mp (read'.symm ▸ atTime.2)⟩,read'⟩
    · rintro ⟨k,⟨lo,hi⟩,rfl⟩
      exact ⟨(inCore_strict A d.1).monotone lo,(inCore_strict A d.1).monotone hi⟩
  rw [qrimReturnWindow_oldSupport]
  change (A.strip d.1).chart '' _ = range (D.curve d.1 ∘ C.parameter omitRow)
  rw [range_comp,times,params,image_image]
  ext p
  constructor
  · rintro ⟨z,⟨near,inAxis⟩,rfl⟩
    let t := clockBetween A d z.1 near
    have pick := abs_le.mp near
    refine ⟨t,⟨?_,?_⟩,?_⟩
    · change qrimReturnClock d.2-qrimReturnRadius A d.1 ≤ z.1
      linarith [pick.1]
    · change z.1 ≤ qrimReturnClock d.2+qrimReturnRadius A d.1
      linarith [pick.2]
    · exact (edgePoint_inCore A d.1 t).trans (congrArg (A.strip d.1).chart
        (Prod.ext rfl inAxis.symm))
  · rintro ⟨t,⟨early,late⟩,rfl⟩
    have lo : qrimReturnClock d.2-qrimReturnRadius A d.1 ≤ (t : ℝ) := early
    have hi : (t : ℝ) ≤ qrimReturnClock d.2+qrimReturnRadius A d.1 := late
    refine ⟨((t : ℝ),0),⟨abs_le.mpr ⟨?_,?_⟩,rfl⟩,(edgePoint_inCore A d.1 t).symm⟩ <;> linarith

private theorem omittedPiece_ends (A : ExactRibbonAtlas D) (active : Finset E)
    (d : Dart E) (live : d.1 ∈ active) :
    let C := qrimReturnCuts A active
    let piece := qrimOmittedReturnPiece A active d live
    (C.drawing D).curve piece 0 = qrimReturnPort A d 3 ∧
      (C.drawing D).curve piece 1 = qrimReturnPort A d 1 := by
  dsimp only
  constructor
  · rw [OrderedEdgeCuts.drawing_curve,OrderedEdgeCuts.parameter,middleParameter_zero]
    change D.curve d.1 ((qrimReturnCuts A active).time d.1
      (qrimOmittedReturnPiece A active d live).2.castSucc) = _
    rw [(named_times A active d live).1,edgePoint_inCore,qrimReturnPort_rowLeft]
    rfl
  · rw [OrderedEdgeCuts.drawing_curve,OrderedEdgeCuts.parameter,middleParameter_one]
    change D.curve d.1 ((qrimReturnCuts A active).time d.1
      (qrimOmittedReturnPiece A active d live).2.succ) = _
    rw [(named_times A active d live).2,edgePoint_inCore,qrimReturnPort_rowRight]
    rfl

/-- The even pieces are all the old curves that stay. Piece 0
on an uncut occurrence is the whole original curve. -/
def qrimClippedReturnGraph (A : ExactRibbonAtlas D) (active : Finset E) :
    MultiGraph (V ⊕ (qrimReturnCuts A active).Cut) {p : (qrimReturnCuts A active).Piece // p.2.val%2 = 0} :=
  let C := qrimReturnCuts A active
  ⟨fun p => (C.graph G).src p.val,fun p => (C.graph G).dst p.val⟩

/-- The plane drawing of the return graph with the old intervals of the paid crossings clipped. -/
def qrimClippedReturnDrawing (A : ExactRibbonAtlas D) (active : Finset E) :
    PlaneDrawing (qrimClippedReturnGraph A active) := by
  let old := (qrimReturnCuts A active).drawing D
  exact ⟨old.point,old.point_injective,fun p => old.curve p.val,
    fun p => old.curve_zero p.val,fun p => old.curve_one p.val,
    fun a b s t hs ht same =>
      let h := old.interior_injective a.val b.val s t hs ht same
      ⟨Subtype.ext h.1,h.2⟩,
    fun e t ht v same => old.interior_avoids e.val t ht v same⟩

/-- The clipped return drawing lies inside the original drawing. -/
theorem qrimClippedReturnDrawing_support (A : ExactRibbonAtlas D) (active : Finset E) :
    (qrimClippedReturnDrawing A active).support ⊆ D.support := by
  rw [← (qrimReturnCuts A active).drawing_support D]
  rintro p (vertex | along)
  · exact Or.inl vertex
  · obtain ⟨e,t,read⟩ := mem_iUnion.mp along
    exact Or.inr (mem_iUnion.mpr ⟨e.val,t,read⟩)

/-- After the two literal interval deletions the remaining old graph
matches each window at exactly the two intended P ports. -/
theorem qrimClippedReturnDrawing_window (A : ExactRibbonAtlas D) (active : Finset E)
    (d : Dart E) (live : d.1 ∈ active) :
    (qrimClippedReturnDrawing A active).support ∩ qrimReturnWindow A d =
      {qrimReturnPort A d 3,qrimReturnPort A d 1} := by
  let C := qrimReturnCuts A active
  let old := C.drawing D
  let removed := qrimOmittedReturnPiece A active d live
  let retained := qrimClippedReturnDrawing A active
  have stopped : removed.2.val%2 ≠ 0 := by
    change (if d.2 then 1 else 3)%2 ≠ 0
    cases d.2 <;> decide
  have full := qrimReturnWindow_omitted_range A active d live
  have ends := omittedPiece_ends A active d live
  ext p
  constructor
  · rintro ⟨onClipped,onWindow⟩
    obtain ⟨t,rfl⟩ := full.subset ⟨qrimClippedReturnDrawing_support A active onClipped,onWindow⟩
    rcases eq_or_ne t 0 with rfl | afterStart
    · exact Or.inl ends.1
    rcases eq_or_ne t 1 with rfl | beforeEnd
    · exact Or.inr (mem_singleton_iff.mpr ends.2)
    have proper : Inside t := inside_of_ne_endpoints afterStart beforeEnd
    have avoided (v : V ⊕ C.Cut) : retained.point v ≠ old.curve removed t :=
      fun same => old.interior_avoids removed t proper v same.symm
    rcases onClipped with ⟨v,atSite⟩ | along
    · exact (avoided v atSite).elim
    · obtain ⟨e,s,read⟩ := mem_iUnion.mp along
      rcases eq_or_ne s 0 with rfl | later
      · rw [retained.curve_zero] at read
        exact (avoided _ read).elim
      rcases eq_or_ne s 1 with rfl | earlier
      · rw [retained.curve_one] at read
        exact (avoided _ read).elim
      have same := (old.interior_injective e.val removed s t (inside_of_ne_endpoints later earlier)
        proper read).1
      exact (stopped (same ▸ e.property)).elim
  · intro atPort
    have start : qrimReturnPort A d 3 ∈ retained.support ∩ qrimReturnWindow A d := by
      refine ⟨Or.inl ⟨(C.graph G).src removed,(old.curve_zero removed).symm.trans ends.1⟩,?_⟩
      exact (full.superset ⟨0,ends.1⟩).2
    have finish : qrimReturnPort A d 1 ∈ retained.support ∩ qrimReturnWindow A d := by
      refine ⟨Or.inl ⟨(C.graph G).dst removed,(old.curve_one removed).symm.trans ends.2⟩,?_⟩
      exact (full.superset ⟨1,ends.2⟩).2
    rcases mem_insert_iff.mp atPort with rfl | last
    · exact start
    · exact (mem_singleton_iff.mp last).symm ▸ finish

end SymPlGH.TwoSorted
