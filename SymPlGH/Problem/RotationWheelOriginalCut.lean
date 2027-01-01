module

public import SymPlGH.Problem.Measured.MeasuredOriginalCutRotation
public import SymPlGH.Problem.RotationWheelOriginalDrawing

/-!
# Measured cut orders in the original wheel realization

A sufficiently small product-norm cut on the restored original drawing
meets its straight tails. Their directions are the measured spoke rays,
so all original vertex cuts read the given rotation rows.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Bridge.RotationWheel

open Set unitInterval
open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.MultiGraph.PolygonalDrawing.TwoSidedStripData
open PlanarHom.PlanarityLRRealization PlanarHom.RadialPottsAssemblyGeometry
open PlanarHom.DiskSquareMap PlanarHom.CirclePoleChart
open SymPlGH.Source SymPlGH.Bridge.RotationContour

variable {V E : Type} [Fintype V] [Fintype E] {G : MultiGraph V E}
  [DecidableEq (Dart E)] (R : RotationRows G)
  {d : PolygonalDrawing (graph R)} {D : d.TwoSidedStripData} {positive : Bool}
  {rays : Dart (Edge E) → Plane} {F : ∀ a, D.EndpointFan positive a (rays a)}
  (C : CircleClipping F (ContinuousMap.id I))

private theorem originalPath_first (e : E) (t : I) (before : (t : ℝ) ≤ 1/2) :
    originalPath R C e t = d.drawing.point (.inr (G.src e)) +
      (2 * (t : ℝ) * C.radius) • normalizedFan F (spokeCenter (e,true)) 0 := by
  have split := Path.trans_apply (spokeTail C (e,true))
    ((railPath R C e).trans (spokeTail C (e,false)).symm) t
  rw [dite_eq_left before,spokeTail_eq] at split
  exact split

private theorem originalPath_after_half (e : E) (t : I) (after : 1/2 < (t : ℝ)) :
    ∃ u : I, (u : ℝ) = 2 * (t : ℝ) - 1 ∧
      originalPath R C e t = ((railPath R C e).trans (spokeTail C (e,false)).symm) u := by
  have split := Path.trans_apply (spokeTail C (e,true))
    ((railPath R C e).trans (spokeTail C (e,false)).symm) t
  rw [dite_eq_right (not_le.mpr after)] at split
  exact ⟨_,rfl,split⟩

private theorem originalPath_middle (e : E) (t : I)
    (after : 1/2 < (t : ℝ)) (before : (t : ℝ) ≤ 3/4) :
    ∃ s : I, originalPath R C e t = railPath R C e s := by
  obtain ⟨u,parameter,split⟩ := originalPath_after_half R C e t after
  have middle := Path.trans_apply (railPath R C e) (spokeTail C (e,false)).symm u
  have early : (u : ℝ) ≤ 1/2 := by rw [parameter]; linarith
  rw [dite_eq_left early] at middle
  exact ⟨_,split.trans middle⟩

private theorem originalPath_last (e : E) (t : I) (after : 3/4 < (t : ℝ)) :
    originalPath R C e t = d.drawing.point (.inr (G.dst e)) +
      (4 * (1 - (t : ℝ)) * C.radius) • normalizedFan F (spokeCenter (e,false)) 0 := by
  obtain ⟨u,parameter,split⟩ := originalPath_after_half R C e t (by linarith)
  have last := Path.trans_apply (railPath R C e) (spokeTail C (e,false)).symm u
  have late : ¬ (u : ℝ) ≤ 1/2 := by rw [parameter]; linarith
  rw [dite_eq_right late] at last
  rw [split,last]
  change spokeTail C (e,false) (unitInterval.symm _) = _
  rw [spokeTail_eq,unitInterval.coe_symm_eq]
  change d.drawing.point (.inr (G.dst e)) +
    ((1 - (2 * (u : ℝ) - 1)) * C.radius) • normalizedFan F (spokeCenter (e,false)) 0 = _
  rw [parameter]
  have scale : (1 - (2 * (2 * (t : ℝ) - 1) - 1)) * C.radius =
      4 * (1 - (t : ℝ)) * C.radius := by ring
  rw [scale]

private theorem railPath_radius_ge (e : E) (t : I) (v : V) :
    C.radius ≤ rayLength (railPath R C e t - d.drawing.point (.inr v)) := by
  by_contra! closer
  have disk : railPath R C e t ∈ C.hostDisk (.inr v) := closer.le
  rcases (railPath_mem_hostDisk_iff R C e v t).mp disk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [Path.source] at closer
    have reach := spokeTail_radius C (e,true) (1 : I)
    rw [Path.target] at reach
    change rayLength (C.port (spokeCenter (e,true)) 0 - d.drawing.point (.inr (G.src e))) =
      (1 : ℝ) * C.radius at reach
    rw [one_mul] at reach
    exact (not_lt_of_ge reach.ge closer)
  · rw [Path.target] at closer
    have reach := spokeTail_radius C (e,false) (1 : I)
    rw [Path.target] at reach
    change rayLength (C.port (spokeCenter (e,false)) 0 - d.drawing.point (.inr (G.dst e))) =
      (1 : ℝ) * C.radius at reach
    rw [one_mul] at reach
    exact (not_lt_of_ge reach.ge closer)

/-- Both outgoing germs of the restored drawing use the same
normalized directions as the clipped wheel's measured ports. -/
theorem originalDrawing_straightGerm (a : Dart E) :
    StraightGerm ((originalDrawing R C).dartPath a) ((originalDrawing R C).point (G.dartPair a).1)
      (normalizedFan F (spokeCenter a) 0) := by
  rcases a with ⟨e,b⟩
  cases b
  · refine ⟨1/8,4*C.radius,by norm_num,mul_pos (by norm_num) C.radius_pos,fun t bounded => ?_⟩
    have last : 3/4 < (unitInterval.symm t : ℝ) := by
      rw [unitInterval.coe_symm_eq]
      linarith
    change originalPath R C e (unitInterval.symm t) = d.drawing.point (.inr (G.dst e)) +
      ((4*C.radius)*(t : ℝ)) • normalizedFan F (spokeCenter (e,false)) 0
    rw [originalPath_last R C e (unitInterval.symm t) last,unitInterval.coe_symm_eq]
    have rescaled : 4*(1-(1-(t : ℝ)))*C.radius = (4*C.radius)*(t : ℝ) := by ring
    rw [rescaled]
  · refine ⟨1/2,2*C.radius,by norm_num,mul_pos (by norm_num) C.radius_pos,fun t bounded => ?_⟩
    change originalPath R C e t = d.drawing.point (.inr (G.src e)) +
      ((2*C.radius)*(t : ℝ)) • normalizedFan F (spokeCenter (e,true)) 0
    rw [originalPath_first R C e t bounded]
    have rescaled : 2*(t : ℝ)*C.radius = (2*C.radius)*(t : ℝ) := by ring
    rw [rescaled]

/-- Every sufficiently small trim in this drawing recovers the literal
spoke direction at each original port. -/
theorem originalDrawing_cut_agrees {r : ℝ} (small : 2*r < C.radius)
    (T : (originalDrawing R C).Trimming r) (v : V) :
    OriginalCutRayAgreement R T v (F := F) := by
  rintro ⟨⟨e,b⟩,own⟩
  cases b
  · have site : G.src e = v := own
    subst v
    let t := T.left e
    have start : 0 < (t : ℝ) := (T.left_inside e).1
    have before : (t : ℝ) < 1/3 := (T.left_bounds e).2
    refine ⟨2 * (t : ℝ) * C.radius,mul_pos (mul_pos (by norm_num) start) C.radius_pos,?_⟩
    change originalPath R C e t - d.drawing.point (.inr (G.src e)) = _
    rw [originalPath_first R C e t (by linarith),add_sub_cancel_left]
    rfl
  · have site : G.dst e = v := own
    subst v
    let t := T.right e
    have before : (t : ℝ) < 1 := (T.right_inside e).2
    have after : 2/3 < (t : ℝ) := (T.right_bounds e).1
    have last : 3/4 < (t : ℝ) := by
      by_contra! early
      obtain ⟨s,middle⟩ := originalPath_middle R C e t (by linarith) early
      have radius := railPath_radius_ge R C e s (G.dst e)
      have compare := rayLength_le_two_norm (originalPath R C e t - d.drawing.point (.inr (G.dst e)))
      have atCut := T.right_sphere e
      change dist (originalPath R C e t) (d.drawing.point (.inr (G.dst e))) = r at atCut
      rw [dist_eq_norm] at atCut
      rw [atCut,middle] at compare
      linarith
    refine ⟨4 * (1 - (t : ℝ)) * C.radius,
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr before)) C.radius_pos,?_⟩
    change originalPath R C e t - d.drawing.point (.inr (G.dst e)) = _
    rw [originalPath_last R C e t last,add_sub_cancel_left]
    rfl

/-- One uniform trim on the restored original drawing is small enough to read
all named clipped spokes, leaving the usual separation margin at each site. -/
theorem exists_originalDrawing_trim :
    ∃ r : ℝ, ∃ T : (originalDrawing R C).Trimming r,
      0 < r ∧
      (∀ v p, p ∈ (originalDrawing R C).forbidden v →
        4*r < dist p ((originalDrawing R C).point v)) ∧
      ∀ v, OriginalCutRayAgreement R T v (F := F) := by
  obtain ⟨r₀,positive,margin⟩ := (originalDrawing R C).exists_vertex_radius
  let r := min r₀ (C.radius / 4)
  have pos : 0 < r := lt_min positive (div_pos C.radius_pos (by norm_num))
  have small : 2*r < C.radius := by linarith [min_le_right r₀ (C.radius/4),C.radius_pos]
  have shrunk (v : V) (p : Plane) (h : p ∈ (originalDrawing R C).forbidden v) :
      4*r < dist p ((originalDrawing R C).point v) := by
    have bound : r ≤ r₀ := min_le_left _ _
    linarith [margin v p h]
  let T := (originalDrawing R C).trimming pos shrunk
  exact ⟨r,T,pos,shrunk,fun v => originalDrawing_cut_agrees R C small T v⟩

/-- A planar rotation has an ordinary plane realization with a common trim
whose actual circle orders read the prescribed rows, up to local reversal. -/
theorem exists_originalDrawing_rotationCuts (plane : (rotationSystem R).planarEulerMeasure = 0) :
    ∃ old : PlaneDrawing G, ∃ r : ℝ, ∃ T : old.Trimming r,
      0 < r ∧ (∀ v p, p ∈ old.forbidden v → 4*r < dist p (old.point v)) ∧
      ∀ v : V, let n := (R.row v).length
        ∃ pole : Plane, ∃ order : Fin n ≃ T.PortAt v,
          rayLength pole = 1 ∧ (∀ p, T.squarePortDirection v p ≠ pole) ∧
          StrictMono (fun i => height pole (T.squarePortDirection v (order i))) ∧
          (Function.Semiconj (fun i => (T.originalDart v (order i)).val)
              (finRotate n) R.rotation ∨
            Function.Semiconj (fun i => (T.originalDart v (order i)).val)
              (finRotate n) R.rotation.symm) := by
  obtain ⟨_,_,_,_,clip,charts,_⟩ := exists_labelled_clipping R plane
  obtain ⟨r,T,positive,margin,fit⟩ := exists_originalDrawing_trim R clip
  refine ⟨originalDrawing R clip,r,T,positive,margin,fun v => ?_⟩
  obtain ⟨order,circle,gap,strict,rotation⟩ :=
    original_cut_rotation R clip T v (charts (.inr v)) positive (fit v)
  exact ⟨(charts (.inr v)).pole,order,circle,gap,strict,rotation⟩

end SymPlGH.Bridge.RotationWheel
