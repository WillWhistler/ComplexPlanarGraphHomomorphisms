module

public import SymPlGH.Problem.RadialPlaneHomeomorph
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.LinearAlgebra.AffineSpace.Ordered
public import Mathlib.Order.Interval.Set.IsoIoo

/-!
# Positive direction-dependent radial changes

A continuous positive factor on the unit directions scales each
native ray independently. Finitely many specified positive speeds
extend to such a factor while preserving a common upper bound.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.RadialPottsAssemblyGeometry

open MultiGraph Set Filter Topology Metric

instance : CompactSpace UnitRay := by
  have compact : IsCompact {x : Plane | rayLength x = 1} := by
    refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      (isClosed_eq continuous_rayLength continuous_const) ?_
    intro x unit
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_rayLength x).trans_eq unit
  exact isCompact_iff_compactSpace.mp compact

private theorem unitDirection_pos_smul {x : Plane} (live : x ≠ 0) {s : ℝ} (pos : 0 < s) :
    unitDirection (s • x) (smul_ne_zero pos.ne' live) = unitDirection x live := by
  apply Subtype.ext
  change (rayLength (s • x))⁻¹ • (s • x) = (rayLength x)⁻¹ • x
  rw [rayLength_smul,abs_of_pos pos,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]

def scaleRay (f : UnitRay → ℝ) (x : Plane) : Plane :=
  if live : x ≠ 0 then f (unitDirection x live) • x else 0

theorem scaleRay_leftInverse (f : UnitRay → ℝ) (positive : ∀ z, 0 < f z) :
    Function.LeftInverse (scaleRay (fun z => (f z)⁻¹)) (scaleRay f) := by
  intro x
  by_cases live : x ≠ 0
  · have pos := positive (unitDirection x live)
    have first : scaleRay f x = f (unitDirection x live) • x := by
      rw [scaleRay,dite_eq_left live]
    rw [first,scaleRay,dite_eq_left (smul_ne_zero pos.ne' live),
      unitDirection_pos_smul live pos,inv_smul_smul₀ pos.ne']
  · obtain rfl := not_ne_iff.mp live
    simp [scaleRay]

theorem scaleRay_continuous (f : UnitRay → ℝ) (cont : Continuous f)
    (positive : ∀ z, 0 < f z) : Continuous (scaleRay f) := by
  let live := {x : Plane | x ≠ 0}
  have openLive : IsOpen live := isClosed_singleton.isOpen_compl
  have away : ContinuousOn (scaleRay f) live := by
    have direction : Continuous (fun x : live => unitDirection x.val x.prop) := by
      apply Continuous.subtype_mk
      have radius := continuous_rayLength.comp (continuous_subtypeVal : Continuous (Subtype.val : live → Plane))
      exact (radius.inv₀ (fun x => (rayLength_pos_of_ne_zero x.prop).ne')).smul continuous_subtypeVal
    apply continuousOn_iff_continuous_domRestrict.mpr
    have scale := (cont.comp direction).smul
      (continuous_subtypeVal : Continuous (Subtype.val : live → Plane))
    convert scale using 1
    funext x
    change scaleRay f x.val = f (unitDirection x.val x.prop) • x.val
    have liveX : (x : Plane) ≠ 0 := x.prop
    rw [scaleRay,dite_eq_left liveX]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases here : x ≠ 0
  · exact away.continuousAt (openLive.mem_nhds here)
  · obtain rfl := not_ne_iff.mp here
    obtain ⟨M,bounds⟩ := (isCompact_range cont).bddAbove
    have rZero : rayLength (0 : Plane) = 0 := by norm_num [rayLength]
    have scaleZero : scaleRay f 0 = 0 := by simp [scaleRay]
    rw [ContinuousAt,scaleZero,tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun y : Plane => M * rayLength y) (fun _ => norm_nonneg _) (fun y => ?_) ?_
    · by_cases liveY : y ≠ 0
      · rw [scaleRay,dite_eq_left liveY]
        apply (norm_le_rayLength _).trans
        rw [rayLength_smul,abs_of_pos (positive _)]
        exact mul_le_mul_of_nonneg_right (bounds (mem_range_self _)) (rayLength_nonneg y)
      · obtain rfl := not_ne_iff.mp liveY
        simp [scaleRay,rZero]
    · have continuousBound : Continuous (fun y : Plane => M * rayLength y) :=
        continuous_const.mul continuous_rayLength
      have tends := continuousBound.continuousAt (x := 0)
      change Tendsto (fun y : Plane => M * rayLength y) (𝓝 0) (𝓝 (M * rayLength 0)) at tends
      rwa [rZero,mul_zero] at tends

/-- Positive continuous scaling of each ray has the reciprocal
scaling as its continuous inverse. -/
def rayScaleHomeomorph (f : UnitRay → ℝ) (cont : Continuous f) (positive : ∀ z, 0 < f z) : Plane ≃ₜ Plane where
  toFun := scaleRay f
  invFun := scaleRay fun z => (f z)⁻¹
  left_inv := scaleRay_leftInverse f positive
  right_inv := by
    intro x
    simpa only [inv_inv] using scaleRay_leftInverse (fun z => (f z)⁻¹)
      (fun z => inv_pos.mpr (positive z)) x
  continuous_toFun := scaleRay_continuous f cont positive
  continuous_invFun := scaleRay_continuous _ (cont.inv₀ (fun z => (positive z).ne')) (fun z => inv_pos.mpr (positive z))

/-- The ray scale homeomorphism fixes the origin. -/
@[simp] theorem rayScaleHomeomorph_apply_zero (f : UnitRay → ℝ) (cont : Continuous f) (positive : ∀ z, 0 < f z) :
    rayScaleHomeomorph f cont positive 0 = 0 := by simp [rayScaleHomeomorph,scaleRay]

end PlanarHom.RadialPottsAssemblyGeometry
