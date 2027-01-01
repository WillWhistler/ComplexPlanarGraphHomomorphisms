module

public import SymPlGH.Problem.AllVertexLocalRays
public import SymPlGH.Problem.AlternatingBoundaryDrawing
public import SymPlGH.Problem.CommonSignedFaceClipping
public import SymPlGH.Problem.Measured.MeasuredSignedCornerArcs
public import PlanarHom.OccurrenceKasteleynEdgeCollars
public import Mathlib.Data.Bool.Basic

/-!
# An occurrence-indexed drawing of all face contours on the original graph

Follow the displaced original side of a dart and its actual arrival
sector. Every face orbit keeps those two steps at every visit.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry PlanarHom.CirclePoleChart
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open Set unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
    [DecidableEq (Dart E)] {R : RotationRows G}

private def faceStripTime (forward : Bool) : C(I,I) :=
  if forward then ContinuousMap.id I else ⟨unitInterval.symm,continuous_symm⟩

private theorem faceStripTime_injective (forward : Bool) : Function.Injective (faceStripTime forward) := by
  cases forward
  · exact unitInterval.symm_bijective.injective
  · exact Function.injective_id

private theorem faceStripTime_inside (forward : Bool) {t : I} (inside : Inside t) :
    Inside (faceStripTime forward t) := by
  cases forward
  · exact (inside_symm_iff t).2 inside
  · exact inside

private alias shiftedSide_ne := Bool.not_ne_self

abbrev MeasuredDisplacedFaceBoundary.opposite (a : Dart E) := (reversePerm E) a
open MeasuredDisplacedFaceBoundary
abbrev MeasuredDisplacedFaceBoundary.faceStep (R : RotationRows G) := R.rotation * reversePerm E

/-- Every original directed face visit is drawn on its own side of the
literal source ribbon and then around its arrival corner. The whole
alternating orbit drawing avoids the unchanged source graph. Its centres,
disk radii and two types of steps remain available for local access paths. -/
theorem exists_displacedFaceBoundary_withGeometry (M : MeasuredPlaneDrawing R)
    (d : PolygonalDrawing G) (same : d.drawing = M.drawing)
    (forward : ∀ v, (M.row v).Forward) {width radius : ℝ} (widthPos : 0 < width) (radiusPos : 0 < radius) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < radius ∧ ∃ s : I, 0 < (s : ℝ) ∧ (s : ℝ) < width ∧ ∃ A :
        PlaneDrawing (permutationArrows (alternatingBoundaryStep (faceStep R))),
      Disjoint A.support M.drawing.support ∧
      (∀ (a : Dart E) (t : I) (v : V), Inside t →
        ρ < rayLength (A.curve (a,false) t-M.drawing.point v)) ∧
      (∀ (a : Dart E) (t : I),
        rayLength (A.curve (a,true) t-M.drawing.point (G.dartPair (opposite a)).1) = ρ) ∧
      (∀ (a : Dart E) (t : I) (b : HostDart G (G.dartPair (opposite a)).1),
        circleRay (A.curve (a,true) t-M.drawing.point (G.dartPair (opposite a)).1) ≠ M.ray b.val) ∧
      (∃ δ > ρ, Pairwise (fun v w => Disjoint (Metric.closedBall (M.drawing.point v) δ)
          (Metric.closedBall (M.drawing.point w) δ)) ∧
        ∀ (v : V) (p : Plane), rayLength (p-M.drawing.point v) < δ →
          (p ∈ M.drawing.support ↔ p = M.drawing.point v ∨
            ∃ a : Dart E, (G.dartPair a).1 = v ∧ circleRay (p-M.drawing.point v) = M.ray a)) ∧
      (∀ (a : Dart E) (t : I), ∃ u : I, Inside u ∧ A.curve (a,false) t =
        (d.originalStripData.sideRibbon (!a.2)).band a.1 (u,s)) ∧
      ∀ a : Dart E,
        let v := (G.dartPair (opposite a)).1
        (M.portRank v ⟨opposite a,rfl⟩).val+1 < (R.row v).length →
        ∃ lo hi : ℝ,
          A.curve (a,true) 0 = measuredCirclePoint (M.drawing.point v) ρ (M.pole v) lo ∧
          A.curve (a,true) 1 = measuredCirclePoint (M.drawing.point v) ρ (M.pole v) hi ∧
          ∀ t : I, ∃ h ∈ Icc lo hi,
            A.curve (a,true) t = measuredCirclePoint (M.drawing.point v) ρ (M.pole v) h := by
  let face := faceStep R
  let host (a : Dart E) := (G.dartPair a).1
  have faceHost (a : Dart E) : host (face a) = host (opposite a) :=
    R.rotation_host (opposite a)
  have original : d.refineSingle.drawing = M.drawing := same
  let strips := d.originalStripData
  have germ (a : Dart E) : StraightGerm (d.refineSingle.drawing.dartPath a)
      (d.refineSingle.drawing.point (G.dartPair a).1) (M.ray a) := by
    change StraightGerm (d.drawing.dartPath a) (d.drawing.point (G.dartPair a).1) (M.ray a)
    rw [same]
    exact M.germ a
  let fan (side : Bool) (a : Dart E) := Classical.choice (strips.exists_endpointFan side a (M.ray a) (germ a))
  obtain ⟨ε,εPos,works⟩ := M.exists_signedEndpoints_atSmallWidths fan
  let u := min (min ε width/2) (1/2)
  have uPos : 0 < u := lt_min (half_pos (lt_min εPos widthPos)) (by norm_num)
  let s : I := ⟨u,⟨uPos.le,(min_le_right _ _).trans (by norm_num)⟩⟩
  have smallPos : 0 < (s : ℝ) := uPos
  have limit : u < min ε width := (min_le_left _ _).trans_lt (half_lt_self (lt_min εPos widthPos))
  obtain ⟨offPole,bracket,ordered⟩ := works s smallPos (limit.trans_le (min_le_left _ _))
  have sWidth : (s : ℝ) < width := limit.trans_le (min_le_right _ _)
  obtain ⟨δ,δPos,disks,atSource⟩ := M.drawing.exists_allVertexLocalRays M.ray M.unit M.germ
  let τ := RibbonDrawing.middleParameter 0 s smallPos.le
  have τInj := (RibbonDrawing.middleParameter_strictMono 0 s smallPos).injective
  have sRead : τ 1 = s := RibbonDrawing.middleParameter_one 0 s smallPos.le
  obtain ⟨ρ,positive,smallRadius,raw,rawFirst,rawLast,rawSimple,rawApart,rawClear,rawOutside,rawTime⟩ :=
    exists_displacedFaceSides_withOldTime fan τ τInj (show 0 < (τ 1 : ℝ) by rw [sRead]; exact smallPos)
      (lt_min δPos radiusPos)
  have room : ρ < δ := smallRadius.trans_le (min_le_left _ _)
  have ρFits : ρ < radius := smallRadius.trans_le (min_le_right _ _)
  let endpoint (a : Dart E) (side : Bool) :=
    M.drawing.point (host a) + ρ • normalizedFan (fan side) a s
  let strip (a : Dart E) := (raw (a.1,!a.2)).comp (faceStripTime a.2)
  have stripFirst (a : Dart E) : strip a 0 = endpoint a (!a.2) := by
    rcases a with ⟨e,b⟩
    cases b
    · change raw (e,true) (unitInterval.symm 0) = _
      rw [unitInterval.symm_zero,rawLast,sRead]
      exact congrArg (fun D : PlaneDrawing G => D.point (G.dst e) +
        ρ • circleRay ((fan true (e,false)).direction s)) original
    · change raw (e,false) 0 = _
      rw [rawFirst,sRead]
      exact congrArg (fun D : PlaneDrawing G => D.point (G.src e) +
        ρ • circleRay ((fan false (e,true)).direction s)) original
  have stripLast (a : Dart E) : strip a 1 = endpoint (opposite a) (!a.2) := by
    rcases a with ⟨e,b⟩
    cases b
    · change raw (e,true) (unitInterval.symm 1) = _
      rw [unitInterval.symm_one,rawFirst,sRead]
      exact congrArg (fun D : PlaneDrawing G => D.point (G.src e) +
        ρ • circleRay ((fan true (e,true)).direction s)) original
    · change raw (e,false) 1 = _
      rw [rawLast,sRead]
      exact congrArg (fun D : PlaneDrawing G => D.point (G.dst e) +
        ρ • circleRay ((fan false (e,false)).direction s)) original
  have stripSimple (a : Dart E) : Function.Injective (strip a) :=
    (rawSimple _).comp (faceStripTime_injective a.2)
  have stripApart : Pairwise fun a b : Dart E => Disjoint (range (strip a)) (range (strip b)) := by
    intro a b different
    have rawDifferent : (a.1,!a.2) ≠ (b.1,!b.2) := by
      intro same
      exact different ((reversePerm E).injective same)
    apply (rawApart rawDifferent).mono
    all_goals rintro _ ⟨t,rfl⟩; exact ⟨faceStripTime _ t,rfl⟩
  have stripClear (a : Dart E) (t : I) : strip a t ∉ M.drawing.support := by
    rw [← original]
    exact rawClear _ _
  have stripOutside (a : Dart E) (t : I) (v : V) (inside : Inside t) :
      ρ < rayLength (strip a t-M.drawing.point v) := by
    rw [← original]
    exact rawOutside _ _ (faceStripTime_inside a.2 inside) v
  choose corner cornerFirst cornerLast cornerSimple cornerApart cornerOnCircle cornerOldRay cornerMeet cornerGap using
    fun v : V => M.exists_signedCornerArcs_atVertex_withGap v fan offPole bracket ordered positive
  let turn (a : Dart E) := corner (host (opposite a)) ⟨opposite a,rfl⟩
  have cornerAt (a : Dart E) (v : V) (own : host (opposite a) = v) :
      turn a = corner v ⟨opposite a,own⟩ := by subst v; rfl
  have endpointAt (c : Dart E) (v : V) (own : host c = v) (side : Bool) :
      M.signedCircleEndpoint v fan s ρ side ⟨c,own⟩ = endpoint c side := by
    change M.drawing.point v + ρ • normalizedFan (fan side) c s = _
    change _ = M.drawing.point (host c) + ρ • normalizedFan (fan side) c s
    rw [own]
  have startRead (a : Dart E) : M.faceCornerStart (host (opposite a)) ⟨opposite a,rfl⟩ =
      ⟨opposite a,rfl⟩ := by
    simp only [faceCornerStart,ite_eq_left (forward (host (opposite a)))]
  have finishRead (a : Dart E) : M.faceCornerFinish (host (opposite a)) ⟨opposite a,rfl⟩ =
      ⟨face a,faceHost a⟩ := by
    simp only [faceCornerFinish,ite_eq_left (forward (host (opposite a)))]
    rfl
  have turnFirst (a : Dart E) : turn a 0 = strip a 1 := by
    change corner (host (opposite a)) ⟨opposite a,rfl⟩ 0 = _
    rw [cornerFirst,startRead,endpointAt,stripLast]
    rfl
  have turnLast (a : Dart E) : turn a 1 = strip (face a) 0 := by
    change corner (host (opposite a)) ⟨opposite a,rfl⟩ 1 = _
    rw [cornerLast,finishRead,endpointAt,stripFirst]
  have turnSimple (a : Dart E) : Function.Injective (turn a) := cornerSimple _ _
  have radiusRead (a : Dart E) (t : I) :
      rayLength (turn a t-M.drawing.point (host (opposite a))) = ρ := cornerOnCircle _ _ _
  have dartClear (a : Dart E) (t : I) (b : HostDart G (host (opposite a))) :
      circleRay (turn a t-M.drawing.point (host (opposite a))) ≠ M.ray b.val := cornerOldRay _ _ _ _
  have inDisk {p : Plane} {v : V}
      (radiusEq : rayLength (p-M.drawing.point v) = ρ) : p ∈ Metric.closedBall (M.drawing.point v) δ := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (norm_le_rayLength _).trans (radiusEq.trans_le room.le)
  have turnClear (a : Dart E) (t : I) : turn a t ∉ M.drawing.support := by
    intro onOld
    rcases (atSource (host (opposite a)) (turn a t) ((radiusRead a t).trans_lt room)).mp onOld with
      centre | ⟨b,own,ray⟩
    · have nonzero := radiusRead a t
      rw [centre,sub_self,show rayLength (0 : Plane) = 0 by norm_num [rayLength]] at nonzero
      exact positive.ne' nonzero.symm
    · exact dartClear a t ⟨b,own⟩ ray
  have turnApart : Pairwise fun a b : Dart E => Disjoint (range (turn a)) (range (turn b)) := by
    intro a b different
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,samePoint⟩
    have own : host (opposite a) = host (opposite b) := by
      by_contra sep
      exact Set.disjoint_left.mp (disks sep) (inDisk (radiusRead a s))
        (samePoint ▸ inDisk (radiusRead b t))
    have distinct : (⟨opposite a,own⟩ : HostDart G (host (opposite b))) ≠ ⟨opposite b,rfl⟩ :=
      fun same => different ((reversePerm E).injective (congrArg Subtype.val same))
    have located : turn a s = corner (host (opposite b)) ⟨opposite a,own⟩ s :=
      congrArg (fun route : C(I,Plane) => route s) (cornerAt a _ own)
    exact Set.disjoint_left.mp (cornerApart _ distinct) ⟨s,rfl⟩ ⟨t,samePoint.trans located⟩
  have endpointRadius (a : Dart E) (side : Bool) :
      rayLength (endpoint a side-M.drawing.point (host a)) = ρ := by
    change rayLength (M.drawing.point (host a) + ρ • normalizedFan (fan side) a s -
      M.drawing.point (host a)) = _
    rw [add_sub_cancel_left,rayLength_smul,abs_of_pos positive,normalizedFan_circle,mul_one]
  have matchCorner (a b : Dart E) (side : Bool) (t : I) (samePoint : turn b t = endpoint a side) :
      (a = opposite b ∧ side = a.2 ∧ t = 0) ∨
      (a = face b ∧ side = !a.2 ∧ t = 1) := by
    let v := host (opposite b)
    have own : host a = v := by
      by_contra sep
      exact Set.disjoint_left.mp (disks sep) (inDisk (endpointRadius a side))
        (samePoint ▸ inDisk (radiusRead b t))
    have atEnd : turn b t = M.signedCircleEndpoint v fan s ρ side ⟨a,own⟩ :=
      samePoint.trans (endpointAt a v own side).symm
    have exactMatch := cornerMeet v ⟨opposite b,rfl⟩ ⟨a,own⟩ side t atEnd
    rw [startRead,finishRead] at exactMatch
    exact exactMatch.imp (fun h => ⟨congrArg Subtype.val h.1,h.2⟩)
      (fun h => ⟨congrArg Subtype.val h.1,h.2⟩)
  have meet (a b : Dart E) (s t : I) (samePoint : strip a s = turn b t) :
      (a = b ∧ s = 1 ∧ t = 0) ∨ (a = face b ∧ s = 0 ∧ t = 1) := by
    have offInterior : ¬ Inside s := by
      intro inside
      have large := stripOutside a s (host (opposite b)) inside
      rw [samePoint,radiusRead] at large
      exact (lt_irrefl _ large)
    by_cases atStart : s = 0
    · subst s
      rw [stripFirst] at samePoint
      rcases matchCorner a b (!a.2) t samePoint.symm with ⟨_,bad,_⟩ | ⟨label,_,atTime⟩
      · exact (shiftedSide_ne a.2 bad).elim
      · exact Or.inr ⟨label,rfl,atTime⟩
    · have atLast : s = 1 := by
        by_contra notLast
        exact offInterior (PlaneDrawing.inside_of_ne_endpoints atStart notLast)
      subst s
      rw [stripLast] at samePoint
      rcases matchCorner (opposite a) b (!a.2) t samePoint.symm with ⟨label,_,atTime⟩ | ⟨_,bad,_⟩
      · exact Or.inl ⟨(reversePerm E).injective label,rfl,atTime⟩
      · change (!a.2) = !(!a.2) at bad
        exact (shiftedSide_ne (!a.2) bad.symm).elim
  let A := alternatingBoundaryDrawing face strip turn turnFirst turnLast stripSimple turnSimple stripApart turnApart meet
  have offGraph : ∀ a t, A.curve a t ∉ M.drawing.support := by
    rintro ⟨a,b⟩ t
    cases b
    · exact stripClear a t
    · exact turnClear a t
  refine ⟨ρ,positive,ρFits,s,smallPos,sWidth,A,?_,stripOutside,radiusRead,dartClear,
    ⟨δ,room,disks,atSource⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ (⟨a,rfl⟩ | onCurve) onOld
    · exact offGraph a 0 ((A.curve_zero a).symm ▸ onOld)
    · obtain ⟨a,t,rfl⟩ := Set.mem_iUnion.mp onCurve
      exact offGraph a t onOld
  · intro a t
    obtain ⟨u,interior,atTime⟩ := rawTime (a.1,!a.2) (faceStripTime a.2 t)
    refine ⟨u,interior,?_⟩
    rw [sRead] at atTime
    exact atTime
  · intro a v ordinary
    let left : HostDart G v := ⟨opposite a,rfl⟩
    let right : HostDart G v := ⟨face a,faceHost a⟩
    let pole := M.pole v
    let lo := M.signedEndpointHeight fan left.val.2 left.val s
    let hi := M.signedEndpointHeight fan (!right.val.2) right.val s
    have endpointChart (b : HostDart G v) (side : Bool) :
        M.signedCircleEndpoint v fan s ρ side b =
          measuredCirclePoint (M.drawing.point v) ρ pole (M.signedEndpointHeight fan side b.val s) := by
      have supportPole : normalizedFan (fan side) b.val s ≠ pole := by
        simpa only [pole,b.property] using offPole side b.val
      change M.drawing.point v + ρ • normalizedFan (fan side) b.val s =
        M.drawing.point v + ρ • poleAtHeight pole (height (M.pole (G.dartPair b.val).1)
          (normalizedFan (fan side) b.val s))
      rw [b.property,poleAtHeight_height (M.poleCircle v) (normalizedFan_circle (fan side) b.val s) supportPole]
    refine ⟨lo,hi,?_,?_,?_⟩
    · change corner v left 0 = _
      rw [cornerFirst,startRead]
      exact endpointChart left _
    · change corner v left 1 = _
      rw [cornerLast,finishRead]
      exact endpointChart right _
    · intro t
      have ordinaryRead : (M.portRank v (M.faceCornerStart v left)).val+1 < (R.row v).length := by
        rw [startRead]
        exact ordinary
      have reads := cornerGap v left t ordinaryRead
      rw [startRead,finishRead] at reads
      exact reads

/-- Draw the full alternating face boundary at a common small radius. -/
theorem exists_displacedFaceBoundary (M : MeasuredPlaneDrawing R)
    (d : PolygonalDrawing G) (same : d.drawing = M.drawing)
    (forward : ∀ v, (M.row v).Forward) :
    ∃ (ρ : ℝ), 0 < ρ ∧ ∃ A : PlaneDrawing (permutationArrows (alternatingBoundaryStep (faceStep R))),
      Disjoint A.support M.drawing.support ∧
      (∀ (a : Dart E) (t : I) (v : V), Inside t →
        ρ < rayLength (A.curve (a,false) t-M.drawing.point v)) ∧
      (∀ (a : Dart E) (t : I),
        rayLength (A.curve (a,true) t-M.drawing.point (G.dartPair (opposite a)).1) = ρ) ∧
      (∀ (a : Dart E) (t : I) (b : HostDart G (G.dartPair (opposite a)).1),
        circleRay (A.curve (a,true) t-M.drawing.point (G.dartPair (opposite a)).1) ≠ M.ray b.val) ∧
      ∃ δ > ρ, Pairwise (fun v w => Disjoint (Metric.closedBall (M.drawing.point v) δ)
        (Metric.closedBall (M.drawing.point w) δ)) ∧
        ∀ (v : V) (p : Plane), rayLength (p-M.drawing.point v) < δ →
          (p ∈ M.drawing.support ↔ p = M.drawing.point v ∨
            ∃ a : Dart E, (G.dartPair a).1 = v ∧ circleRay (p-M.drawing.point v) = M.ray a) := by
  obtain ⟨ρ,live,_,s,_,_,A,disjoint,strip,turn,clear,room,_,_⟩ :=
    M.exists_displacedFaceBoundary_withGeometry d same forward zero_lt_one zero_lt_one
  exact ⟨ρ,live,A,disjoint,strip,turn,clear,room⟩

end SymPlGH.Bridge.RotationWheel.MeasuredPlaneDrawing
