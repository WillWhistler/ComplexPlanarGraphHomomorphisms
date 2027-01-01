module

public import SymPlGH.Problem.TrimPreservesGerms
public import SymPlGH.Problem.PuncturedPlaneRegion
public import PlanarHom.PlanarPolygonalization
public import PlanarHom.OccurrenceKasteleynCircleClippingBridge

/-!
# Polygonal redrawing with the original endpoint germs

Keep every middle corridor outside a smaller ball about every host.
Near its original endpoint, the polygonal replacement is then on
the literal original radial ray. Its speed may change.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarityLRRealization Set unitInterval
open scoped Convex

variable {V E : Type} {G : MultiGraph V E} [Finite V] [Finite E]

private theorem small_corridors (d : PlaneDrawing G) {r : ℝ} (T : d.Trimming r) (positive : 0 < r)
    (margin : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v)) :
    ∃ C : T.Corridors, ∀ e z, z ∈ C.region e → ∀ v, r/2 < dist z (d.point v) := by
  obtain ⟨C⟩ := T.exists_corridors positive margin
  let away : Set Plane := ⋂ v, {z | r/2 < dist z (d.point v)}
  have openAway : IsOpen away := isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_const (continuous_id.dist continuous_const))
  let region (e : E) := connectedComponentIn (C.region e ∩ away) (T.port (e,false))
  have contained (e : E) : T.middle e ⊆ C.region e ∩ away := by
    refine subset_inter (C.contains_middle e) ?_
    rintro _ ⟨t,atMiddle,rfl⟩
    apply mem_iInter.mpr
    intro v
    exact (half_lt_self positive).trans_le (T.middle_outside positive margin e t atMiddle v)
  have seed (e : E) : T.port (e,false) ∈ C.region e ∩ away := contained e (T.port_mem_middle (e,false))
  let small : T.Corridors := {
    region := region
    isOpen := fun e => isOpen_planeComponentIn ((C.isOpen e).inter openAway) _
    isConnected := fun e => isConnected_connectedComponentIn_iff.mpr (seed e)
    contains_middle := fun e => (T.isConnected_middle e).isPreconnected.subset_connectedComponentIn
      (T.port_mem_middle (e,false)) (contained e)
    pairwise_disjoint := fun e f ne => (C.pairwise_disjoint e f ne).mono
      ((connectedComponentIn_subset _ _).trans inter_subset_left)
      ((connectedComponentIn_subset _ _).trans inter_subset_left)
    avoids_forbidden := fun e => ((connectedComponentIn_subset _ _).trans inter_subset_left).trans (C.avoids_forbidden e) }
  exact ⟨small,fun e _ h v => mem_iInter.mp (connectedComponentIn_subset _ _ h).2 v⟩

omit [Finite V] [Finite E] in
private theorem chosenEdge_in_envelope (d : PlaneDrawing G) {r : ℝ} (T : d.Trimming r)
    (C : T.Corridors) (positive : 0 < r)
    (margin : ∀ v p, p ∈ d.forbidden v → 4*r < dist p (d.point v)) (e : E) :
    ((C.polygonalDrawing positive margin).chain e).support ⊆ C.edgeEnvelope e :=
  (Classical.choose_spec (C.exists_polygonal_edge positive margin e)).2

private theorem germ_near_origin {r : ℝ} {f : C(I,Plane)} {p v : Plane} (positive : 0 < r)
    {ε k : ℝ} (epsPos : 0 < ε)
    (germ : ∀ t : I, (t : ℝ) ≤ ε → f t = p + (k*(t : ℝ)) • v) :
    ∃ t : I, 0 < (t : ℝ) ∧ (t : ℝ) ≤ ε ∧ dist (f t) p < r/2 := by
  have start : f 0 = p := by simpa using germ 0 epsPos.le
  let U := {t : I | (t : ℝ) < ε ∧ dist (f t) p < r/2}
  have openU : IsOpen U :=
    (isOpen_lt continuous_subtypeVal continuous_const).inter
      (isOpen_lt (f.continuous.dist continuous_const) continuous_const)
  obtain ⟨δ,δpos,covered⟩ := Metric.isOpen_iff.mp openU 0
    ⟨epsPos,by rw [start,dist_self]; exact half_pos positive⟩
  let t : I := ⟨min (δ/2) (1/2),⟨(lt_min (half_pos δpos) (by norm_num)).le,
    (min_le_right _ _).trans (by norm_num)⟩⟩
  have tPos : 0 < (t : ℝ) := lt_min (half_pos δpos) (by norm_num)
  have within : t ∈ Metric.ball (0 : I) δ := by
    change |(t : ℝ) - 0| < δ
    rw [sub_zero,abs_of_pos tPos]
    exact (min_le_left _ _).trans_lt (half_lt_self δpos)
  have bounds := covered within
  exact ⟨t,tPos,bounds.1.le,bounds.2⟩

/-- Any finite loopless drawing with specified actual straight
germs has a polygonal replacement at the same vertices along the
same outgoing rays. -/
theorem exists_polygonalDrawing_along_germs (d : PlaneDrawing G)
    (loopless : ∀ e, G.src e ≠ G.dst e) (rays : Dart E → Plane)
    (germs : ∀ a, StraightGerm (d.dartPath a) (d.point (G.dartPair a).1) (rays a)) :
    ∃ polygon : PolygonalDrawing G, polygon.drawing.point = d.point ∧
      ∀ a, StraightGerm (polygon.drawing.dartPath a) (polygon.drawing.point (G.dartPair a).1) (rays a) := by
  obtain ⟨r,T,positive,margin,radialGerm⟩ := d.exists_trimming_along_germs rays germs
  obtain ⟨C,regionFar⟩ := small_corridors d T positive margin
  let polygon := C.polygonalDrawing positive margin
  refine ⟨polygon,rfl,?_⟩
  intro a
  obtain ⟨fresh,freshNe,ε,k,epsPos,kPos,germ⟩ := polygon.exists_dart_straightGerm a
  let p := d.point (G.dartPair a).1
  let f := polygon.drawing.dartPath a
  have initial (t : I) (time : (t : ℝ) ≤ ε) : f t = p + (k*(t : ℝ)) • fresh := germ t time
  obtain ⟨t,tPos,tBound,near⟩ := germ_near_origin positive epsPos initial
  have inSupport : f t ∈ (polygon.chain a.1).support := by
    rw [polygon.chain_support_eq_curve_range]
    rcases a with ⟨e,b⟩
    cases b
    · exact ⟨unitInterval.symm t,rfl⟩
    · exact ⟨t,rfl⟩
  have ownPort : T.portVertex (a.1,!a.2) = (G.dartPair a).1 := by
    rcases a with ⟨e,b⟩
    cases b <;> rfl
  have otherPort : T.portVertex (a.1,a.2) ≠ (G.dartPair a).1 := by
    rcases a with ⟨e,b⟩
    cases b
    · exact loopless e
    · exact (loopless e).symm
  have outsideOther : f t ∉ T.radial (a.1,a.2) := by
    intro lands
    have farBall := T.radial_subset_closedBall positive (a.1,a.2) lands
    have nearBall : f t ∈ Metric.closedBall p r :=
      Metric.mem_closedBall.mpr ((lt_trans near (half_lt_self positive)).le)
    exact Set.disjoint_left.mp (d.radius_closedBalls_disjoint positive margin otherPort) farBall nearBall
  have outsideCorridor : f t ∉ C.region a.1 :=
    fun hit => (regionFar a.1 (f t) hit (G.dartPair a).1).not_gt near
  have onRay : f t ∈ T.radial (a.1,!a.2) := by
    have envelope := chosenEdge_in_envelope d T C positive margin a.1 inSupport
    rcases a with ⟨e,b⟩
    cases b
    · exact envelope.resolve_left (fun h => h.elim outsideOther outsideCorridor)
    · exact (envelope.resolve_right outsideOther).resolve_right outsideCorridor
  obtain ⟨distance,distancePos,site⟩ := radialGerm a
  change f t ∈ [d.point (T.portVertex (a.1,!a.2)) -[ℝ] T.port (a.1,!a.2)] at onRay
  rw [ownPort,site,segment_eq_image_lineMap] at onRay
  obtain ⟨u,inInterval,along⟩ := onRay
  have alongRay : f t = p + (u*distance) • rays a := by
    rw [← along,AffineMap.lineMap_apply_module]
    change _ = d.point (G.dartPair a).1 + (u*distance) • rays a
    module
  have motion : (k*(t : ℝ)) • fresh = (u*distance) • rays a :=
    add_left_cancel ((initial t tBound).symm.trans alongRay)
  have uPos : 0 < u := by
    have noZero : u ≠ 0 := by
      intro zero
      rw [zero,zero_mul,zero_smul] at motion
      exact smul_ne_zero (mul_pos kPos tPos).ne' freshNe motion
    exact lt_of_le_of_ne inInterval.1 noZero.symm
  let scale := (u*distance)/(k*(t : ℝ))
  have scalePos : 0 < scale := div_pos (mul_pos uPos distancePos) (mul_pos kPos tPos)
  have rescale : fresh = scale • rays a := by
    apply smul_right_injective Plane (mul_pos kPos tPos).ne'
    change (k*(t : ℝ)) • fresh = (k*(t : ℝ)) • (scale • rays a)
    rw [motion,smul_smul]
    have exactScale : k*(t : ℝ)*scale = u*distance := by
      dsimp only [scale]
      rw [mul_div_left_comm,div_self (mul_pos kPos tPos).ne',mul_one]
    rw [exactScale]
  refine ⟨ε,k*scale,epsPos,mul_pos kPos scalePos,fun s within => ?_⟩
  change f s = p + ((k*scale)*(s : ℝ)) • rays a
  rw [initial s within,rescale,smul_smul]
  congr 2
  ring

end PlanarHom.MultiGraph.PlaneDrawing
