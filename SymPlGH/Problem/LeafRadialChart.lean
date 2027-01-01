module

public import SymPlGH.Problem.VertexStarLocalChart
public import SymPlGH.Problem.SimpleArcAmbientAxis
public import SymPlGH.Problem.DartArcGerms

/-!
# Local radial coordinates at a vertex with one outgoing dart

The incident original arc is straightened with its parameter retained.
The compact complement of its first-exit slice isolates that branch
from the rest of the drawing.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.MultiGraph.PlaneDrawing

open Kasteleyn Set unitInterval RibbonDrawing RadialPottsAssemblyGeometry

variable {V E : Type} {G : MultiGraph V E}

/-- The exact radial comparison at a leaf of an arbitrary finite
plane drawing. -/
theorem exists_leaf_radialChart [Finite V] [Finite E] (D : PlaneDrawing G) (v : V)
    {U : Set Plane} (openU : IsOpen U) (site : D.point v ∈ U)
    (a : {a : Dart E // (G.dartPair a).1 = v})
    (unique : ∀ b : {a : Dart E // (G.dartPair a).1 = v}, b = a) :
    ∃ (F : Plane ≃ₜ Plane) (W : Set Plane)
      (direction : {a : Dart E // (G.dartPair a).1 = v} → Plane)
      (c : {a : Dart E // (G.dartPair a).1 = v} → I) (positive : ∀ a, 0 < c a),
      IsOpen W ∧ (0 : Plane) ∈ W ∧ W ⊆ F '' U ∧ F (D.point v) = 0 ∧
      Function.Injective direction ∧
      (∀ a, c a < half ∧ rayLength (direction a) = 1) ∧
      (∀ a (t : I), F (D.dartPath a.val (middleParameter 0 (c a) (positive a).le t)) =
        (t : ℝ) • direction a) ∧
      F '' D.support ∩ W = (⋃ a, segment ℝ (0 : Plane) (direction a)) ∩ W := by
  let A := {a : Dart E // (G.dartPair a).1 = v}
  have nonloop : G.src a.val.1 ≠ G.dst a.val.1 := by
    intro loop
    have revSource : (G.dartPair (a.val.1,!a.val.2)).1 = v := by
      have start := a.prop
      cases dir : a.val.2 <;> simpa [dartPair,dir,loop] using start
    let rev : A := ⟨(a.val.1,!a.val.2),revSource⟩
    have same := congrArg (fun b : A => b.val.2) (unique rev)
    change (!a.val.2) = a.val.2 at same
    cases orient : a.val.2 <;> simp [orient] at same
  obtain ⟨axis,axisRead⟩ := exists_parametrizedSimpleArcChart
    (D.dartArc a.val) (D.dartArc_injective a.val nonloop)
  obtain ⟨H,_,vInside,midpointOutside⟩ := D.exists_vertexDisk_avoidingMidpoints v openU site
  obtain ⟨c,positive,short,S,reads,_⟩ :=
    D.exists_firstExitVertexStar H v vInside (fun b => midpointOutside b.val.1)
  obtain ⟨U',openU',rootU',supportU'⟩ :=
    D.exists_localSupport_eq_vertexStar positive S reads ⟨a⟩
  have cLive : (c a : ℝ) ≠ 0 := ne_of_gt (positive a : (0 : ℝ) < (c a : ℝ))
  let scale : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero (c a : ℝ)⁻¹ (inv_ne_zero cLive)
  let F := axis.symm.trans scale
  let W := F '' (U' ∩ U)
  let direction (_ : A) : Plane := (1,0)
  have armCoord (b : A) (t : I) : F (S.arm b t) = (t : ℝ) • direction b := by
    have same : b = a := unique b
    subst b
    rw [reads]
    let time := middleParameter 0 (c a) (positive a).le t
    change (c a : ℝ)⁻¹ • axis.symm ((D.dartArc a.val) time) = (t : ℝ) • direction a
    rw [← axisRead time,axis.symm_apply_apply]
    have atTime : (time : ℝ) = (c a : ℝ) * (t : ℝ) := by simp [time,middleParameter]
    rw [Prod.smul_mk,Prod.smul_mk,smul_eq_mul,smul_eq_mul,atTime,← mul_assoc,inv_mul_cancel₀ cLive]
    simp
  have root : F (D.point v) = 0 := by simpa using armCoord a 0
  have dirs : Function.Injective direction := fun b d _ => (unique b).trans (unique d).symm
  refine ⟨F,W,direction,c,positive,F.isOpenMap _ (openU'.inter openU),⟨_,⟨rootU',site⟩,root⟩,
    image_mono inter_subset_right,root,dirs,?_,?_,?_⟩
  · intro b
    exact ⟨short b,by norm_num [direction,rayLength]⟩
  · intro b t
    rw [← reads]
    exact armCoord b t
  · have supportBoth : D.support ∩ (U' ∩ U) = (⋃ b, range (S.arm b)) ∩ (U' ∩ U) := by
      rw [← inter_assoc,supportU',inter_assoc]
    rw [← Set.image_inter F.injective,supportBoth,Set.image_inter F.injective,image_iUnion]
    congr 1
    congr 1
    funext b
    rw [← Path.range_segment,← Set.range_comp]
    apply congrArg range
    funext t
    rw [Function.comp_apply,armCoord,Path.segment_apply,AffineMap.lineMap_apply_module',
      sub_zero,add_zero]

end PlanarHom.MultiGraph.PlaneDrawing
