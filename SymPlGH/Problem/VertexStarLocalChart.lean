module

public import SymPlGH.Problem.VertexStarLocalSupport
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Local radial coordinates of the actual drawing

The original first-exit arms can be straightened in a disk chosen inside
the given open neighbourhood. Removing the compact trimmed remainder then
gives exact support equality in a smaller open neighbourhood.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type*} {G : MultiGraph V E}

/-- A closed disk about the old vertex, small enough to avoid every original
edge midpoint and contained in the specified open neighbourhood. -/
theorem exists_vertexDisk_avoidingMidpoints [Finite E] (D : PlaneDrawing G) (v : V)
    {U : Set Plane} (openU : IsOpen U) (site : D.point v ∈ U) :
    ∃ H : Plane ≃ₜ Plane, homeomorphicClosedDisk H ⊆ U ∧
      D.point v ∈ interior (homeomorphicClosedDisk H) ∧
      ∀ e : E, D.curve e half ∉ homeomorphicClosedDisk H := by
  let midpoints := range (fun e : E => D.curve e half)
  have off : D.point v ∉ midpoints := by
    rintro ⟨e,equal⟩
    exact D.interior_avoids e half half_inside v equal
  have closed : IsClosed midpoints := (finite_range _).isClosed
  obtain ⟨δ,δpos,near⟩ := Metric.isOpen_iff.mp (openU.inter closed.isOpen_compl)
    (D.point v) (show D.point v ∈ U ∩ midpointsᶜ from ⟨site,off⟩)
  let r := δ/2
  have positive : 0 < r := half_pos δpos
  let H : Plane ≃ₜ Plane :=
    (Homeomorph.smulOfNeZero r positive.ne').trans (Homeomorph.addLeft (D.point v))
  have close : homeomorphicClosedDisk H ⊆ Metric.ball (D.point v) δ := by
    rintro _ ⟨x,hx,rfl⟩
    have size : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
    change dist (D.point v + r • x) (D.point v) < δ
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg positive.le]
    exact (mul_le_of_le_one_right positive.le size).trans_lt (half_lt_self δpos)
  refine ⟨H,fun _ h => (near (close h)).1,?_,?_⟩
  · rw [homeomorphicClosedDisk_interior_eq]
    refine ⟨0,Metric.mem_ball_self zero_lt_one,?_⟩
    change D.point v + r • (0 : Plane) = D.point v
    simp
  · intro e live
    exact (near (close live)).2 (mem_range_self e)

/-- At a vertex with two distinct outgoing darts, there are ambient radial
coordinates in which the literal drawing support, locally, consists exactly
of the straight named rays. The pointwise read retains the parameters of
the chosen original first-exit slices. -/
theorem exists_vertexStar_radialChart [Finite V] [Finite E] (D : PlaneDrawing G) (v : V)
    {U : Set Plane} (openU : IsOpen U) (site : D.point v ∈ U)
    {i j : {a : Dart E // (G.dartPair a).1 = v}} (different : i ≠ j) :
    ∃ (F : Plane ≃ₜ Plane) (W : Set Plane)
      (direction : {a : Dart E // (G.dartPair a).1 = v} → Plane)
      (c : {a : Dart E // (G.dartPair a).1 = v} → I) (positive : ∀ a, 0 < c a),
      IsOpen W ∧ (0 : Plane) ∈ W ∧ W ⊆ F '' U ∧ F (D.point v) = 0 ∧
      Function.Injective direction ∧
      (∀ a, c a < half ∧ rayLength (direction a) = 1) ∧
      (∀ a (t : I), F (D.dartPath a.val (middleParameter 0 (c a) (positive a).le t)) =
        (t : ℝ) • direction a) ∧
      F '' D.support ∩ W = (⋃ a, segment ℝ (0 : Plane) (direction a)) ∩ W := by
  obtain ⟨H,_,vInside,midpointOutside⟩ := D.exists_vertexDisk_avoidingMidpoints v openU site
  obtain ⟨c,positive,short,S,reads,_⟩ :=
    D.exists_firstExitVertexStar H v vInside (fun a => midpointOutside a.val.1)
  obtain ⟨U',openU',rootU',supportU'⟩ :=
    D.exists_localSupport_eq_vertexStar positive S reads ⟨i⟩
  obtain ⟨slice,_,radialRead,_,_,_⟩ := S.exists_radialIsotopy different
  let C := roundDiskChart H
  let F := (slice 1).trans C.symm
  let W := F '' (U' ∩ U)
  let direction (a : {a : Dart E // (G.dartPair a).1 = v}) := C.symm (D.dartPath a.val (c a))
  have armCoord (a : {a : Dart E // (G.dartPair a).1 = v}) (t : I) :
      F (S.arm a t) = (t : ℝ) • direction a := by
    change C.symm (slice 1 (S.arm a t)) = _
    rw [radialRead]
    exact ProperVertexStar.roundDiskChord_center_coordinates H (D.dartPath a.val (c a)) t
  have root : F (D.point v) = 0 := by simpa using armCoord i 0
  refine ⟨F,W,direction,c,positive,F.isOpenMap _ (openU'.inter openU),⟨_,⟨rootU',site⟩,root⟩,
    image_mono inter_subset_right,root,C.symm.injective.comp S.exit_injective,?_,?_,?_⟩
  · intro a
    exact ⟨short a,(roundDiskChart_mem_frontier H).mp (S.exitOn a)⟩
  · intro a t
    rw [← reads]
    exact armCoord a t
  · have supportBoth : D.support ∩ (U' ∩ U) = (⋃ a, range (S.arm a)) ∩ (U' ∩ U) := by
      rw [← inter_assoc,supportU',inter_assoc]
    rw [← Set.image_inter F.injective,supportBoth,Set.image_inter F.injective,image_iUnion]
    congr 1
    congr 1
    funext a
    rw [← Path.range_segment,← Set.range_comp]
    apply congrArg range
    funext t
    rw [Function.comp_apply,armCoord,Path.segment_apply,AffineMap.lineMap_apply_module',
      sub_zero,add_zero]

end PlanarHom.MultiGraph.PlaneDrawing
