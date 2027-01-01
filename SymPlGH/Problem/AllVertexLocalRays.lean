module

public import SymPlGH.Problem.DartArcGerms
public import SymPlGH.Problem.RadialSectors
public import PlanarHom.PlanarNeighborhoods

/-!
# All original endpoint germs in disjoint vertex disks

Remove the short germ at each incident end from the part used for
compact separation. A loop contributes both of its named germs.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.CirclePoleChart Set unitInterval
open scoped Classical

variable {V E : Type} [Finite V] [Finite E] {G : MultiGraph V E}

/-- In disjoint disks of one common radius the full support of the given
drawing consists exactly of the site and its named radial germs. Both
ends of a loop are retained at the same site. -/
theorem exists_allVertexLocalRays (D : PlaneDrawing G) (ray : Dart E → Plane)
    (unit : ∀ a, rayLength (ray a) = 1)
    (germ : ∀ a, StraightGerm (D.dartPath a) (D.point (G.dartPair a).1) (ray a)) :
    ∃ radius : ℝ, 0 < radius ∧
      Pairwise (fun v w => Disjoint (Metric.closedBall (D.point v) radius) (Metric.closedBall (D.point w) radius)) ∧
      ∀ (v : V) (p : Plane), rayLength (p-D.point v) < radius →
        (p ∈ D.support ↔ p = D.point v ∨
          ∃ a : Dart E, (G.dartPair a).1 = v ∧ circleRay (p-D.point v) = ray a) := by
  choose time speed timePos speedPos straight using germ
  obtain ⟨delta,deltaPos,deltaFits⟩ := finite_positive_lower_bound time timePos
  let cut : I := ⟨min delta (1/3),⟨(lt_min deltaPos (by norm_num)).le,
    (min_le_right _ _).trans (by norm_num)⟩⟩
  have cutPos : 0 < (cut : ℝ) := lt_min deltaPos (by norm_num)
  have cutFits (a : Dart E) : (cut : ℝ) ≤ time a := (min_le_left _ _).trans (deltaFits a)
  let start (v : V) (e : E) : I := if G.src e = v then cut else 0
  let stop (v : V) (e : E) : I := if G.dst e = v then unitInterval.symm cut else 1
  have away (v : V) (e : E) : ∃ r : ℝ, 0 < r ∧
      ∀ t ∈ Icc (start v e) (stop v e), r ≤ dist (D.curve e t) (D.point v) := by
    let body := D.curve e '' Icc (start v e) (stop v e)
    have clear : D.point v ∉ body := by
      rintro ⟨t,ht,atVertex⟩
      by_cases initial : t = 0
      · have incident : G.src e = v := D.point_injective ((D.curve_zero e).symm.trans (initial ▸ atVertex))
        have after : cut ≤ (0 : I) := by simpa only [start,ite_eq_left incident,initial] using ht.1
        exact cutPos.not_ge after
      by_cases final : t = 1
      · have incident : G.dst e = v := D.point_injective ((D.curve_one e).symm.trans (final ▸ atVertex))
        have before : (1 : I) ≤ unitInterval.symm cut := by
          simpa only [stop,ite_eq_left incident,final] using ht.2
        change (1 : ℝ) ≤ 1-(cut : ℝ) at before
        linarith
      exact D.interior_avoids e t (inside_of_ne_endpoints initial final) v atVertex
    have closed : IsClosed body := (isCompact_Icc.image (D.curve e).continuous).isClosed
    obtain ⟨r,positive,room⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ clear
    exact ⟨r,positive,fun t ht => le_of_not_gt
      fun small => room (Metric.mem_ball.mpr small) ⟨t,ht,rfl⟩⟩
  choose clearRadius clearPos clearBody using fun p : V × E => away p.1 p.2
  obtain ⟨room,roomPos,roomFits⟩ := finite_positive_lower_bound clearRadius clearPos
  obtain ⟨width,widthPos,widthFits⟩ := finite_positive_lower_bound
    (fun a => speed a * (cut : ℝ)) (fun a => mul_pos (speedPos a) cutPos)
  obtain ⟨separation,separationPos,far⟩ := D.exists_vertex_radius
  let radius := min (min room width) separation
  have positive : 0 < radius := lt_min (lt_min roomPos widthPos) separationPos
  have rRoom : radius ≤ room := (min_le_left _ _).trans (min_le_left _ _)
  have rWidth : radius ≤ width := (min_le_left _ _).trans (min_le_right _ _)
  have rSep : radius ≤ separation := min_le_right _ _
  refine ⟨radius,positive,fun v w different =>
    (D.radius_closedBalls_disjoint separationPos far different).mono
      (Metric.closedBall_subset_closedBall rSep) (Metric.closedBall_subset_closedBall rSep),?_⟩
  intro v p near
  have fromGerm (a : Dart E) (host : (G.dartPair a).1 = v) (t : I) (early : (t : ℝ) ≤ time a)
      (atPoint : D.dartPath a t = p) :
      p = D.point v ∨ ∃ b : Dart E, (G.dartPair b).1 = v ∧ circleRay (p-D.point v) = ray b := by
    have value : p = D.point v + (speed a * (t : ℝ)) • ray a := by
      rw [← atPoint,straight a t early,host]
    rcases t.property.1.eq_or_lt with zero | live
    · left
      simpa [← zero] using value
    · right
      refine ⟨a,host,?_⟩
      rw [value,add_sub_cancel_left,circleRay_smul_of_unit _ (mul_pos (speedPos a) live) (unit a)]
  constructor
  · rintro (⟨w,rfl⟩ | onCurve)
    · by_cases same : w = v
      · exact Or.inl (congrArg D.point same)
      · have close := (norm_le_rayLength _).trans_lt near
        rw [← dist_eq_norm] at close
        have farther := D.radius_vertex_separation far same
        linarith
    · obtain ⟨e,t,rfl⟩ := Set.mem_iUnion.mp onCurve
      have close : dist (D.curve e t) (D.point v) < clearRadius (v,e) :=
        ((norm_le_rayLength _).trans_lt near).trans_le (rRoom.trans (roomFits (v,e)))
      have offBody : t ∉ Icc (start v e) (stop v e) := fun inside =>
        close.not_ge (clearBody (v,e) t inside)
      by_cases before : t < start v e
      · have incident : G.src e = v := by
          by_contra outside
          simp [start,outside] at before
        have early : (t : ℝ) ≤ time (e,true) := by
          have beforeCut : t < cut := by simpa only [start,ite_eq_left incident] using before
          exact (show (t : ℝ) ≤ (cut : ℝ) from beforeCut.le).trans (cutFits _)
        exact fromGerm (e,true) incident t early rfl
      · have after : stop v e < t := lt_of_not_ge fun h => offBody ⟨le_of_not_gt before,h⟩
        have incident : G.dst e = v := by
          by_contra outside
          have pastEnd : (1 : I) < t := by simpa only [stop,ite_eq_right outside] using after
          exact (not_lt_of_ge le_top) pastEnd
        have early : (unitInterval.symm t : ℝ) ≤ time (e,false) := by
          have afterCut : unitInterval.symm cut < t := by simpa only [stop,ite_eq_left incident] using after
          have h : (unitInterval.symm cut : ℝ) < (t : ℝ) := afterCut
          have reads : (unitInterval.symm t : ℝ) ≤ (cut : ℝ) := by
            change 1-(cut : ℝ) < (t : ℝ) at h
            change 1-(t : ℝ) ≤ (cut : ℝ)
            linarith
          exact reads.trans (cutFits _)
        exact fromGerm (e,false) incident (unitInterval.symm t) early
          (by change D.curve e (unitInterval.symm (unitInterval.symm t)) = _; rw [unitInterval.symm_symm])
  · rintro (rfl | ⟨a,host,read⟩)
    · exact Or.inl ⟨v,rfl⟩
    have nonzero : p-D.point v ≠ 0 := by
      intro zero
      rw [zero,show circleRay (0 : Plane) = 0 by simp [circleRay]] at read
      simpa [← read,rayLength] using unit a
    let t : ℝ := rayLength (p-D.point v)/speed a
    have tSmall : t < (cut : ℝ) := (div_lt_iff₀ (speedPos a)).mpr
      (by rw [mul_comm]; exact near.trans_le (rWidth.trans (widthFits a)))
    let s : I := ⟨t,div_nonneg (rayLength_nonneg _) (speedPos a).le,
      tSmall.le.trans cut.property.2⟩
    have hit : D.dartArc a s = p := by
      change D.dartPath a s = p
      rw [straight a s (tSmall.le.trans (cutFits a)),host]
      have scalar : speed a * (s : ℝ) = rayLength (p-D.point v) := by
        dsimp [s,t]
        rw [mul_comm,div_mul_cancel₀ _ (speedPos a).ne']
      rw [scalar,← read,rayLength_smul_circleRay nonzero,add_sub_cancel]
    have onEdge : p ∈ range (D.curve a.1) := (D.dartArc_range a) ▸ ⟨s,hit⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨a.1,onEdge⟩)

end PlanarHom.MultiGraph.PlaneDrawing
