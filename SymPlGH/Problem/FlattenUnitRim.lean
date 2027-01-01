module

public import SymPlGH.Problem.PlaneOrientation
public import SymPlGH.Problem.RoundDiskChord

/-!
# Straighten the right side of the unit rim

A horizontal shear sends the right circular boundary graph to
the vertical axis, without changing the transverse coordinate.
It has positive orientation because it fixes a distant ball.
-/

@[expose] public section

noncomputable section

namespace PlanarHom.PlaneOrientation

open Set Metric MultiGraph RadialPottsAssemblyGeometry

def rightRimHeight (y : ℝ) : ℝ := Real.sqrt (1-y^2)

theorem rightRimHeight_continuous : Continuous rightRimHeight := by
  unfold rightRimHeight
  fun_prop

/-- Flatten the circular boundary near its point (1,0). -/
def flattenUnitRim : Plane ≃ₜ Plane where
  toFun p := (p.1-rightRimHeight p.2,p.2)
  invFun p := (p.1+rightRimHeight p.2,p.2)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  continuous_toFun := (continuous_fst.sub (rightRimHeight_continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.add (rightRimHeight_continuous.comp continuous_snd)).prodMk continuous_snd

/-- The flattening of the unit rim sends `(1, 0)` to `0`. -/
theorem flattenUnitRim_centre : flattenUnitRim (1,0) = 0 := by
  apply Prod.ext
  · change 1 - Real.sqrt (1-(0 : ℝ)^2) = 0
    norm_num
  · rfl

/-- The flattening of the unit rim preserves the second coordinate. -/
theorem flattenUnitRim_height (p : Plane) : (flattenUnitRim p).2 = p.2 := rfl

/-- The flattening of the unit rim has plane sign `1`. -/
theorem flattenUnitRim_sign : planeSign flattenUnitRim = 1 := by
  let centre : ℂ := (3 : ℂ) * Complex.I
  have cHeight : centre.im = 3 := by simp [centre,Complex.mul_im]
  unfold planeSign
  apply windingAt_eq_one_of_fixed_ball (complexRead flattenUnitRim) 0 centre zero_lt_one
    (show (0 : ℝ) < 1 from zero_lt_one)
  intro z close
  have dist : ‖z - centre‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_eq_norm] using close
  have bound := (Complex.abs_im_le_norm (z-centre)).trans dist
  rw [Complex.sub_im,cHeight] at bound
  have yPos : (2 : ℝ) ≤ z.im := by linarith [(abs_le.mp bound).1]
  have vanish : rightRimHeight z.im = 0 := by
    exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  have fixed : flattenUnitRim (complexPlane z) = complexPlane z := by
    apply Prod.ext
    · change z.re - rightRimHeight z.im = z.re
      rw [vanish,sub_zero]
    · rfl
  change complexPlane.symm (flattenUnitRim (complexPlane z)) = z
  rw [fixed,complexPlane.symm_apply_apply]

private theorem radius_rhs (p : Plane) (smallY : |p.2| < 1) :
    rightRimHeight p.2 ^ 2 = 1 - p.2^2 := by
  apply Real.sq_sqrt
  have bound := abs_lt.mp smallY
  have pPos : 0 < (1 : ℝ) + p.2 := by linarith [bound.1]
  nlinarith [mul_pos (sub_pos.mpr bound.2) pPos]

/-- On the right local branch, the closed disk is the closed left
half-plane in the flattened coordinates. -/
theorem flattenUnitRim_nonpos_iff (p : Plane) (right : 0 < p.1) (smallY : |p.2| < 1) :
    (flattenUnitRim p).1 ≤ 0 ↔ rayLength p ≤ 1 := by
  have sqrtNonneg : 0 ≤ rightRimHeight p.2 := Real.sqrt_nonneg _
  have rrNonneg : 0 ≤ rayLength p := rayLength_nonneg _
  change p.1 - rightRimHeight p.2 ≤ 0 ↔ rayLength p ≤ 1
  rw [sub_nonpos,← sq_le_sq₀ right.le sqrtNonneg,← sq_le_sq₀ rrNonneg zero_le_one,
    radius_rhs p smallY,rayLength_sq]
  constructor <;> intro h <;> linarith

/-- On the right local branch, the open disk is the open left
half-plane in the flattened coordinates. -/
theorem flattenUnitRim_neg_iff (p : Plane) (right : 0 < p.1) (smallY : |p.2| < 1) :
    (flattenUnitRim p).1 < 0 ↔ rayLength p < 1 := by
  have sqrtNonneg : 0 ≤ rightRimHeight p.2 := Real.sqrt_nonneg _
  have rrNonneg : 0 ≤ rayLength p := rayLength_nonneg _
  change p.1 - rightRimHeight p.2 < 0 ↔ rayLength p < 1
  rw [sub_neg,← sq_lt_sq₀ right.le sqrtNonneg,← sq_lt_sq₀ rrNonneg zero_le_one,
    radius_rhs p smallY,rayLength_sq]
  constructor <;> intro h <;> linarith

end PlanarHom.PlaneOrientation
